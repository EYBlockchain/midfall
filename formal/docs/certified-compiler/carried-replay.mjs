// Local experiment only. No network, RPC, keys, or transaction submission.
// Run from formal/ using the instructions in README.md.
import { strict as assert } from 'node:assert'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { readFileSync as read, writeFileSync } from 'node:fs'
import { bls12_381 as bls } from '@noble/curves/bls12-381.js'
import { join } from 'node:path'
import { Common, Mainnet, Hardfork } from '@ethereumjs/common'
import { createEVM } from '@ethereumjs/evm'
import { createAddressFromString } from '@ethereumjs/util'
import { keccak_256 } from '@noble/hashes/sha3.js'

const solc = process.env.SOLC || 'solc'
const version = execFileSync(solc, ['--version'], { encoding: 'utf8' }).trim()
assert.match(version, /Version: 0\.8\.30\+commit\.73712a01\b/)
console.log(version)
const hex = bytes => Buffer.from(bytes).toString('hex')
const unhex = text => Buffer.from(text, 'hex')
const word = n => unhex(BigInt(n).toString(16).padStart(64, '0'))
const sha = bytes => createHash('sha256').update(bytes).digest('hex')
const selector = '1e8e1e13'

function compile(dir, contract, suffix = '') {
  const file = contract + suffix + '.sol'
  const source = read(join(dir, file))
  const settings = {
    viaIR: true, evmVersion: 'cancun', optimizer: { enabled: true, runs: 1 },
    metadata: { bytecodeHash: 'none', appendCBOR: false },
    outputSelection: { '*': { '*': [
      'evm.bytecode.object', 'evm.deployedBytecode.object',
      'evm.methodIdentifiers'] } }
  }
  const request = { language: 'Solidity', sources: { [file]: { content: source.toString('utf8') } }, settings }
  const result = JSON.parse(execFileSync(solc, ['--standard-json'],
    { input: JSON.stringify(request), maxBuffer: 8 * 1024 * 1024 }))
  assert.deepEqual((result.errors || []).filter(e => e.severity === 'error'), [])
  const { evm } = result.contracts[file][contract]
  const { bytecode, deployedBytecode, methodIdentifiers } = evm
  console.log(file, 'sha256', sha(source), 'creation/template bytes', bytecode.object.length / 2,
    deployedBytecode.object.length / 2)
  return { init: unhex(bytecode.object), runtime: deployedBytecode, methods: methodIdentifiers }
}

const root = process.argv[2]
assert.ok(root, 'Provide the output directory of scripts/CarriedExample.lean')
const evaluator = compile(join(root, 'external'), 'Halo2QuotientEvaluator')
const runtime = unhex(evaluator.runtime.object)
const image = join(root, 'evaluator.bin')
if (process.argv[3] === '--pin') {
  writeFileSync(image, runtime, { flag: 'wx' })
  console.log('evaluator', runtime.length, 'bytes, pin', hex(keccak_256(runtime)))
  process.exit(0)
}
assert.deepEqual(runtime, read(image))

// The small example uses τ = 1. Both outer commitments must therefore agree.
// Check the transcript and both argument positions independently of the verifier.
const r = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001n
const big = b => BigInt('0x' + hex(b))
const { Point } = bls.G1
const point = bytes => {
  assert.equal(bytes.length, 128)
  const p = Point.fromAffine({ x: big(bytes.subarray(0, 64)), y: big(bytes.subarray(64)) })
  p.assertValidity()
  return p
}
const domain = word(0x70616972696e672d62617463682d6163632d6b7a670000000000000000n)
const eq = (x, y) => assert.ok(x.equals(y))
function checkTrace({ hashes, calls }, digest, accepted) {
  const end = calls.slice(-5)
  assert.deepEqual(end.map(([id, bytes]) => [id, bytes.length]),
    [[12n, 160], [11n, 256], [12n, 160], [11n, 256], [15n, 768]])
  assert.equal(hashes.length, 1)
  const [preimage] = hashes
  assert.deepEqual(preimage.subarray(0, 32), domain)
  assert.deepEqual(preimage.subarray(32, 64), digest)
  const alpha = big(keccak_256(preimage)) % r || 1n
  const [rhs, lhs, accR, accL] = [64, 192, 320, 448].map(i => point(preimage.subarray(i, i + 128)))
  eq(rhs, lhs)
  eq(accL, Point.BASE)
  eq(accR, accepted ? Point.BASE : Point.BASE.negate())
  const pair = end[4][1]
  for (const [i, outer, inner, off] of [[0, rhs, accR, 0], [2, lhs, accL, 384]]) {
    const msm = end[i][1]
    eq(point(msm.subarray(0, 128)), inner)
    assert.equal(big(msm.subarray(128)), alpha)
    eq(point(pair.subarray(off, off + 128)), outer.add(inner.multiply(alpha)))
  }
  assert.equal(point(pair.subarray(0, 128)).equals(point(pair.subarray(384, 512))), accepted)
  return { preimage, pair }
}

const traces = new Map()
const good = read(join(root, 'qvm', 'good.bin'))
const bad = read(join(root, 'qvm', 'bad.bin'))
assert.deepEqual(good.subarray(0, -32), bad.subarray(0, -32))
assert.deepEqual(good.subarray(-32), word(r - 1n))
assert.deepEqual(bad.subarray(-32), word(1n))
for (const mode of ['qvm', 'direct', 'optimized', 'external']) {
  const split = mode === 'external'
  const dir = join(root, mode)
  const key = compile(dir, 'Halo2VerifyingKey')
  const verifier = compile(dir, 'Halo2Verifier')
  assert.deepEqual(read(join(dir, 'good.bin')), good)
  assert.deepEqual(read(join(dir, 'bad.bin')), bad)
  assert.equal(verifier.methods['verifyProof(bytes,uint256[])'], selector)
  for (const hardfork of [Hardfork.Prague, Hardfork.Osaka]) {
    const evm = await createEVM({ common: new Common({ chain: Mainnet, hardfork }) })
    const opts = { caller: createAddressFromString('0x1000000000000000000000000000000000000001'),
      gasLimit: 16000000n }
    async function create(data, reject = false) {
      const { createdAddress, execResult } = await evm.runCall({ ...opts, data })
      if (reject) {
        assert.equal(execResult.exceptionError?.error, 'revert')
        return
      }
      assert.ifError(execResult.exceptionError)
      const code = Buffer.from(await evm.stateManager.getCode(createdAddress))
      assert.deepEqual(code, Buffer.from(execResult.returnValue))
      return { addr: createdAddress, code, id: word(createdAddress.toString()) }
    }
    const vk = await create(key.init)
    assert.equal(vk.code[0], 0xfe)
    const digest = vk.code.subarray(1, 33)
    const qe = split && await create(evaluator.init)
    if (split) assert.deepEqual(qe.code, runtime)
    const constructor = (keyAddr, evalAddr = qe.id) =>
      Buffer.concat([verifier.init, keyAddr, ...(split ? [evalAddr] : [])])
    await create(constructor(word(0)), true)
    if (split) await create(constructor(vk.id, vk.id), true)
    const vr = await create(constructor(vk.id))
    async function call(data, want, to = vr.addr) {
      const { execResult: res } = await evm.runCall({ ...opts, to, data, isStatic: true })
      assert.equal(res.logs?.length ?? 0, 0)
      if (typeof want === 'string') {
        assert.equal(res.exceptionError?.error, 'revert')
        assert.equal(hex(res.returnValue), want)
      } else {
        assert.ifError(res.exceptionError)
        if (want) assert.deepEqual(Buffer.from(res.returnValue), want)
      }
      return Buffer.from(res.returnValue)
    }
    await call(unhex(verifier.methods['AUTHORIZED_VK()']), vk.id)
    if (split) await call(unhex(verifier.methods['AUTHORIZED_QUOTIENT()']), qe.id)
    await call(Buffer.concat([good, Buffer.of(0)]), '1b99e37c')
    await call(good.subarray(0, -1), '')
    for (const [i, x] of [[0, 1n << 224n], [4, 2n], [5, r], [6, 1n << 224n], [10, 2n], [11, r]]) {
      const malformed = Buffer.from(good)
      word(x).copy(malformed, good.length - (12 - i) * 32)
      await call(malformed, 'f27905ec')
    }
    for (const accepted of [true, false]) {
      const hashes = [], calls = []
      const message = msg => {
        if (msg.depth > 0) calls.push([BigInt(msg.to.toString()), Buffer.from(msg.data)])
      }
      const step = event => {
        if (event.opcode.name === 'KECCAK256' && event.stack.at(-2) === 576n) {
          const p = Number(event.stack.at(-1))
          hashes.push(Buffer.from(event.memory.subarray(p, p + 576)))
        }
      }
      evm.events.on('beforeMessage', message)
      evm.events.on('step', step)
      await call(accepted ? good : bad, accepted ? word(1) : 'c3b0d8cd')
      evm.events.off('step', step)
      evm.events.off('beforeMessage', message)
      const trace = checkTrace({ hashes, calls }, digest, accepted)
      if (traces.has(accepted)) assert.deepEqual(trace, traces.get(accepted))
      else traces.set(accepted, trace)
      if (split) {
        const frames = calls.filter(([id]) => id === big(qe.id))
        assert.equal(frames.length, 1)
        const input = frames[0][1]
        assert.equal(input.length, 0x20e0)
        const output = await call(input, null, qe.addr)
        assert.equal(output.length, 96)
        assert.deepEqual(output.subarray(0, 32), word(0x51554556414c0001n))
        await call(input.subarray(1), '', qe.addr)
        await call(Buffer.concat([input, Buffer.of(0)]), '', qe.addr)
      }
    }
    console.log(mode, hardfork, vr.code.length, 'bytes, both traces and rejection checks passed')
  }
}
