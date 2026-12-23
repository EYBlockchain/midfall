"""Runs the Lean side on generated keys and writes what each check says, key by key.

usage: run-lean.py <keys folder> <results folder> [streams]

The keys folder has `keys/` (or `vm/`, as `make.sh` writes it), `direct/` and `calls/`. Run it in
`formal/` after `lake build midfall-accumulator-proofs midfall-corpus`. It runs
`midfall-corpus` (the facts), `--supported`, `--stage` and `--direct` once over all keys, then
`midfall-accumulator-proofs` on each key that has calls, in parallel streams (default 2), with
`--refused` for the keys that `--supported` finds outside the class. Set LEAN_NUM_THREADS to limit
the threads of each. A key whose results are in `proofs.tsv` already is not run again.
"""
import os, queue, subprocess, sys, threading, time

src, res = sys.argv[1], sys.argv[2]
streams = int(sys.argv[3]) if len(sys.argv) > 3 else 2
keys_dir = os.path.join(src, "keys" if os.path.isdir(os.path.join(src, "keys")) else "vm")
calls_dir, direct_dir = os.path.join(src, "calls"), os.path.join(src, "direct")
os.makedirs(os.path.join(res, "proofs"), exist_ok=True)
corpus = ".lake/build/bin/midfall-corpus"

def once(name, args):
    t = time.time()
    p = subprocess.run([corpus] + args, capture_output=True, text=True)
    open(os.path.join(res, name + ".txt"), "w").write(p.stdout + p.stderr)
    print(f"{name}: {(p.stdout.strip().splitlines() or [''])[-1]} ({time.time() - t:.0f} s)", flush=True)
    return p.stdout

once("corpus", [keys_dir])
supported = once("supported", ["--supported", keys_dir])
once("stage", ["--stage", keys_dir])
once("direct", ["--direct", direct_dir, keys_dir])

refused = {l.split(":")[0] for l in supported.splitlines() if "gen refuses" in l}
summary = os.path.join(res, "proofs.tsv")
done = {l.split("\t")[0] for l in open(summary)} if os.path.exists(summary) else set()
keys = [k for k in sorted(os.listdir(keys_dir))
        if os.path.exists(os.path.join(calls_dir, k + ".json")) and k not in done]
lock = threading.Lock()
todo = queue.Queue()
for k in keys: todo.put(k)

def work():
    while True:
        try: k = todo.get_nowait()
        except queue.Empty: return
        args = [".lake/build/bin/midfall-accumulator-proofs"] + (["--refused"] if k in refused else []) \
            + [os.path.join(keys_dir, k), os.path.join(calls_dir, k + ".json")]
        t = time.time()
        p = subprocess.run(args, capture_output=True, text=True)
        out = p.stdout + p.stderr
        open(os.path.join(res, "proofs", k + ".txt"), "w").write(" ".join(args[1:]) + "\n" + out)
        last = (out.strip().splitlines() or [""])[-1]
        line = f"{k}\t{p.returncode}\t{'refused' if k in refused else 'accepted'}\t{time.time() - t:.0f}s\t{last}"
        with lock:
            open(summary, "a").write(line + "\n")
            print(line, flush=True)

threads = [threading.Thread(target=work) for _ in range(streams)]
for t in threads: t.start()
for t in threads: t.join()
lines = [l.split("\t") for l in open(summary)] if os.path.exists(summary) else []
bad = [l[0] for l in lines if l[1] != "0"]
print(f"proofs: {len(lines)} keys, {len(bad)} failures {bad}")
