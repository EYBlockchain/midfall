// Local experiment only. No network, RPC, keys, or transaction submission.
// Run from formal/ using the instructions in README.md.
import { strict as assert } from 'node:assert'
import { execFileSync, spawnSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { mkdtempSync, readFileSync as read, rmSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { Common, Mainnet, Hardfork } from '@ethereumjs/common'
import { createEVM } from '@ethereumjs/evm'
import { createAddressFromString } from '@ethereumjs/util'
import { keccak_256 } from '@noble/hashes/sha3.js'

const solc = process.env.SOLC || 'solc'
const yulc = process.env.YULC
const version = execFileSync(solc, ['--version'], { encoding: 'utf8' }).trim()
assert.match(version, /Version: 0\.8\.30\+commit\.73712a01\b/)
console.log(version)
const hex = bytes => Buffer.from(bytes).toString('hex')
const unhex = text => Buffer.from(text, 'hex')
const word = n => unhex(BigInt(n).toString(16).padStart(64, '0'))
const sha = bytes => createHash('sha256').update(bytes).digest('hex')
const selector = '1e8e1e13'

function compile(dir, contract, suffix) {
  const file = contract + suffix + '.sol'
  const source = read(join(dir, file))
  const settings = {
    viaIR: true, evmVersion: 'cancun', optimizer: { enabled: true, runs: 200 },
    metadata: { bytecodeHash: 'none', appendCBOR: false },
    outputSelection: { '*': { '*': [...(yulc ? ['ir', 'irOptimized'] : []),
      'evm.bytecode.object', 'evm.deployedBytecode.object',
      'evm.deployedBytecode.immutableReferences', 'evm.methodIdentifiers'] } }
  }
  const request = { language: 'Solidity', sources: { [file]: { content: source.toString('utf8') } }, settings }
  const result = JSON.parse(execFileSync(solc, ['--standard-json'],
    { input: JSON.stringify(request), maxBuffer: 8 * 1024 * 1024 }))
  assert.deepEqual((result.errors || []).filter(e => e.severity === 'error'), [])
  const { ir, irOptimized, evm } = result.contracts[file][contract]
  const { bytecode, deployedBytecode, methodIdentifiers } = evm
  console.log(file, 'sha256', sha(source), 'creation/template bytes', bytecode.object.length / 2,
    deployedBytecode.object.length / 2)
  return { init: unhex(bytecode.object), runtime: deployedBytecode, methods: methodIdentifiers, ir, irOptimized }
}

// Optional feasibility measurement, independent of the solc checks. The CLI
// accepts a larger language than any one theorem necessarily covers.
function tryYul(name, text) {
  const dir = mkdtempSync(join(tmpdir(), 'midfall-yul-'))
  try {
    const src = join(dir, 'source.yul')
    writeFileSync(src, text)
    let classic
    for (const flag of ['--parse-only', '--backend=classic', '--backend=auto']) {
      const p = spawnSync(yulc, [flag, src], { encoding: 'utf8', timeout: 120000 })
      if (p.error) throw p.error
      if (p.status === 1 || p.status === 2) {
        console.log(name, flag, p.status === 1 ? 'parse failed' : 'unsupported')
        if (flag === '--parse-only') break
        continue
      }
      assert.equal(p.status, 0, p.stderr)
      if (flag === '--parse-only') continue
      assert.match(p.stdout.trim(), /^(?:[0-9a-f]{2})+$/)
      const code = unhex(p.stdout.trim())
      console.log(name, flag, code.length, 'bytes')
      if (flag === '--backend=classic') classic = code
    }
    return classic
  } finally {
    rmSync(dir, { recursive: true, force: true })
  }
}

async function probeBackend(key, verifier, expectedKey, good, other) {
  tryYul('key.ir', key.ir)
  const keyInit = tryYul('key.irOptimized', key.irOptimized)
  tryYul('verifier.ir', verifier.ir)
  const init = tryYul('verifier.irOptimized', verifier.irOptimized)
  if (!keyInit || !init) return
  const evm = await createEVM({ common: new Common({ chain: Mainnet, hardfork: Hardfork.Osaka }) })
  const opts = { caller: createAddressFromString('0x1000000000000000000000000000000000000001'),
    gasLimit: 16000000n }
  const { createdAddress, execResult: vk } = await evm.runCall({ ...opts, data: keyInit })
  assert.ifError(vk.exceptionError)
  assert.deepEqual(Buffer.from(vk.returnValue), expectedKey)
  const code = Buffer.concat([init, word(createdAddress.toString())])
  // Inspect what the constructor returns before the EVM checks code deposit.
  const output = await evm.runCode({ ...opts, code })
  assert.ifError(output.exceptionError)
  const size = output.returnValue.length
  const { createdAddress: to, execResult: deployment } = await evm.runCall({ ...opts, data: code })
  console.log('yulc verifier runtime', size, 'bytes, Osaka deployment',
    deployment.exceptionError?.error ?? 'succeeded')
  if (size > 24576) {
    assert.match(deployment.exceptionError?.error ?? '', /code size/)
    return
  }
  assert.ifError(deployment.exceptionError)
  assert.equal(hex(await evm.stateManager.getCode(to)), hex(output.returnValue))
  const run = async data => (await evm.runCall({ ...opts, to, data, isStatic: true })).execResult
  const yes = await run(good)
  assert.ifError(yes.exceptionError)
  assert.equal(hex(yes.returnValue), hex(word(1)))
  assert.equal((await run(other)).exceptionError?.error, 'revert')
  assert.equal((await run(Buffer.concat([good, Buffer.of(0)]))).exceptionError?.error, 'revert')
  console.log('yulc Osaka proof and rejection checks passed')
}

// Independent cross-check for the older ceremony bundle, which has no calldata.bin.
// The trace supplies uncompressed points. This is not a proof of the repacker.
function fromTrace(bundle) {
  const file = name => read(join('fixtures/conformance', bundle, name))
  const reads = JSON.parse(file('trace.json')).transcript_log.filter(x => x.kind === 'read')
  assert.deepEqual(Buffer.concat(reads.map(r => unhex(r.wire_hex))), file('proof.bin'))
  const proof = Buffer.concat(reads.map(r => unhex(r.absorbed_be_hex)))
  const inst = JSON.parse(file('instances.json')).public[0].map(unhex)
  const cd = Buffer.concat([unhex(selector), word(64), word(96 + proof.length),
    word(proof.length), proof, word(inst.length), ...inst])
  assert.equal(cd.length, 4484)
  return cd
}

const ceremony = fromTrace('poseidon')
const test = fromTrace('poseidon-testsrs')
assert.deepEqual(test, read('fixtures/conformance/poseidon-testsrs/calldata.bin'))
assert.notDeepEqual(test, ceremony)

function build(dir, suffix = '') {
  const key = compile(dir, 'Halo2VerifyingKey', suffix)
  const verifier = compile(dir, 'Halo2Verifier', suffix)
  const source = read(join(dir, 'Halo2Verifier' + suffix + '.sol'), 'utf8')
  const stamp = source.match(/BUILD_ID = 0x([0-9a-f]{64});/)
  assert.ok(stamp)
  return { key, verifier, dir, stamp: unhex(stamp[1]) }
}

async function replay(label, { key, verifier, dir, stamp }, good, other, { hash, otherBackend } = {}) {
  const lean = !hash
  assert.equal(verifier.methods['verifyProof(bytes,uint256[])'], selector)
  const refs = Object.values(verifier.runtime.immutableReferences).flat()
  assert.equal(refs.length, 2)
  console.log(label, 'calldata sha256', sha(good), 'immutable offsets', refs.map(r => r.start))
  for (const hardfork of [Hardfork.Prague, Hardfork.Osaka]) {
    const evm = await createEVM({ common: new Common({ chain: Mainnet, hardfork }) })
    const opts = { caller: createAddressFromString('0x1000000000000000000000000000000000000001'),
      gasLimit: 14000000n }
    async function create(data) {
      const { createdAddress, execResult } = await evm.runCall({ ...opts, data })
      assert.ifError(execResult.exceptionError)
      const code = Buffer.from(await evm.stateManager.getCode(createdAddress))
      assert.equal(hex(code), hex(execResult.returnValue))
      return { addr: createdAddress, code }
    }
    const vk = await create(key.init)
    assert.equal(vk.code[0], 0xfe)
    if (lean) assert.deepEqual(vk.code, read(join(dir, 'vk-runtime.bin')))
    else assert.equal(hex(keccak_256(vk.code)), hash)
    const vkWord = word(vk.addr.toString())
    const vr = await create(Buffer.concat([verifier.init, vkWord]))
    const linked = unhex(verifier.runtime.object)
    for (const { start, length } of refs) {
      assert.equal(length, 32)
      assert.equal(vkWord.copy(linked, start), length)
    }
    assert.deepEqual(vr.code, linked)
    console.log(hardfork, 'VK', vk.code.length, hex(keccak_256(vk.code)),
      'verifier', vr.code.length, hex(keccak_256(vr.code)))
    async function call(data, want, expectedError) {
      const { execResult: r } = await evm.runCall({ ...opts, to: vr.addr, data, isStatic: true })
      assert.equal(r.logs?.length ?? 0, 0)
      if (want === 'revert') {
        assert.equal(r.exceptionError?.error, 'revert')
        if (expectedError !== undefined) assert.equal(hex(r.returnValue), expectedError)
      }
      else {
        assert.ifError(r.exceptionError)
        assert.equal(hex(r.returnValue), hex(want))
      }
    }
    await call(good, word(1))
    await call(other, 'revert')
    await call(Buffer.concat([good, Buffer.of(0)]), 'revert')
    await call(Buffer.alloc(0), 'revert')
    await call(unhex(verifier.methods['AUTHORIZED_VK()']), vkWord)
    await call(unhex(verifier.methods['BUILD_ID()']), stamp)
    if (lean) {
      await call(read(join(dir, 'changed-instance.bin')), 'revert')
      // Public Poseidon fixture. One replacement per invocation. The return data
      // distinguishes the preflight and parser guards from the final pairing.
      const modulus = unhex('73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001')
      const points = [...Array.from({ length: 19 }, (_, i) => 100 + 128 * i), 4068, 4292]
      const scalars = [...Array.from({ length: 48 }, (_, i) => 2532 + 32 * i),
        4196, 4228, 4260, 4452]
      assert.equal(good.length, 4484)
      for (const at of points) {
        const bad = Buffer.from(good)
        bad[at] = 1
        await call(bad, 'revert', '')
      }
      for (const at of scalars) {
        const bad = Buffer.from(good)
        assert.equal(modulus.copy(bad, at), 32)
        await call(bad, 'revert', '77530042')
      }
      console.log(label, hardfork, 'checked rejection at', points.length,
        'G1 and', scalars.length, 'scalar positions')
    }
    if (otherBackend) {
      const differentInstance = Buffer.from(good)
      differentInstance[differentInstance.length - 1] ^= 1
      await call(differentInstance, 'revert')
      // Same circuit and SRS. The two payloads still cannot be interchanged.
      const wrongInit = Buffer.concat([otherBackend.verifier.init, vkWord])
      const wrong = await evm.runCall({ ...opts, data: wrongInit })
      assert.equal(wrong.execResult.exceptionError?.error, 'revert')
    }
    console.log(label, hardfork, 'checks passed')
    if (yulc && !lean && hardfork === Hardfork.Osaka) {
      await probeBackend(key, verifier, vk.code, good, other)
    }
  }
}

const dump = '../proofs/solidity-verifier/target/poseidon-fixture-dump'
const vm = build(dump)
const direct = build(dump, '.direct')
assert.notDeepEqual(vm.stamp, direct.stamp)
await replay('ceremony QVM', vm, ceremony, test, {
  hash: '233a1a8063ef1a9bfd30983d3034d3d90ab75ff6ac95c0e72d770bf08dcff51b', otherBackend: direct
})
await replay('ceremony Direct', direct, ceremony, test, {
  hash: 'ada6e4307677e6007e238f6bfccd92b4e80b0bd67dd0c4d47f27e7fa73246527', otherBackend: vm
})
if (process.argv[2]) {
  const dir = process.argv[2]
  assert.deepEqual(read(join(dir, 'calldata.bin')), test)
  const leanVm = build(dir)
  const leanDirectDir = join(dir, 'direct')
  const leanDirect = build(leanDirectDir)
  assert.deepEqual(read(join(leanDirectDir, 'calldata.bin')), test)
  assert.deepEqual(read(join(leanDirectDir, 'changed-instance.bin')),
    read(join(dir, 'changed-instance.bin')))
  await replay('Lean test SRS QVM', leanVm, test, ceremony, { otherBackend: leanDirect })
  await replay('Lean test SRS Direct', leanDirect, test, ceremony, { otherBackend: leanVm })
  const optimizedDir = join(dir, 'optimized')
  const optimized = build(optimizedDir)
  assert.deepEqual(read(join(optimizedDir, 'calldata.bin')), test)
  assert.deepEqual(read(join(optimizedDir, 'changed-instance.bin')),
    read(join(dir, 'changed-instance.bin')))
  assert.deepEqual(optimized.stamp, leanDirect.stamp)
  assert.deepEqual(read(join(optimizedDir, 'Halo2VerifyingKey.sol')),
    read(join(leanDirectDir, 'Halo2VerifyingKey.sol')))
  assert.notDeepEqual(optimized.verifier.init, leanDirect.verifier.init)
  await replay('Lean test SRS optimized Direct', optimized, test, ceremony, { otherBackend: leanVm })
  if (yulc) tryYul('body', read(join(dir, 'body.yul')))
}
