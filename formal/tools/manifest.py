#!/usr/bin/env python3
"""Are the recorded files the ones that their manifest lists?

    tools/manifest.py [corpus/pin-outputs]

`corpus/pin-outputs` is what the pinned Rust generator printed, and the certified generator is
compared with it. Nothing in Lean can tell a file that Rust wrote from one that somebody changed, so
MANIFEST.md records the SHA-256 of each when it was made. This program reads it: under a heading
`## <circuit>` the lines are the files of that folder, under `## Other files` they have their whole
path. It answers

* does every listed file exist, with its recorded hash?
* is every file of the folder listed? MANIFEST.md and circuits.txt are not outputs and have no line;
* are the circuits of the manifest those of circuits.txt, which the test programs read?

As a control, a changed file, a missing file and an unlisted one must each be found, in a list made
from the manifest itself.

It ties the files to the manifest, and the manifest to the commits that changed it; that these are
the outputs of the pin `33281c58` is seen only by running the generator again (MANIFEST.md, Build).

Exit code 0 if every answer is yes, 1 if one is no.
"""
import hashlib, pathlib, re, sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
NOT_LISTED = {"MANIFEST.md", "circuits.txt"}


def listed(text):
    """The hashes of the manifest, by path, its circuits, and what is wrong with its form."""
    out, circuits, bad, folder = {}, [], [], None
    for n, l in enumerate(text.splitlines(), 1):
        if l.startswith("## "):
            folder = "" if l == "## Other files" else l[3:].strip() + "/"
            if folder: circuits.append(folder[:-1])
        elif m := re.fullmatch(r"([0-9a-f]{64})  (\S.*)", l):
            if folder is None: bad.append(f"line {n}: a hash before the first heading"); continue
            if folder + m[2] in out: bad.append(f"{folder + m[2]}: listed twice")
            out[folder + m[2]] = m[1]
        elif re.search(r"\b[0-9a-f]{60,}\b", l): bad.append(f"line {n}: a hash that is not understood")
    return out, circuits, bad


def compare(want, have):
    """What differs between the manifest's hashes and those of the files."""
    return ([f"{p}: listed, but not there" for p in sorted(want.keys() - have.keys())]
            + [f"{p}: there, but not listed" for p in sorted(have.keys() - want.keys())]
            + [f"{p}: not the recorded file (SHA-256 {have[p]})" for p in sorted(want.keys() & have.keys())
               if want[p] != have[p]])


def main():
    folder = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ROOT / "corpus/pin-outputs")
    want, circuits, bad = listed((folder / "MANIFEST.md").read_text())
    have = {str(p.relative_to(folder)): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(folder.rglob("*")) if p.is_file() and p.name != ".DS_Store"
            and str(p.relative_to(folder)) not in NOT_LISTED}
    bad += compare(want, have)
    names = [l.split()[0] for l in (folder / "circuits.txt").read_text().splitlines() if l and l[0] != "#"]
    if not want or not names: bad.append("an empty list")
    bad += [f"{c}: in only one of MANIFEST.md and circuits.txt" for c in sorted(set(circuits) ^ set(names))]
    if len(want) > 2:
        a, b, *_ = want
        control = (compare(want, want | {a: "0" * 64}), compare(want, {p: h for p, h in want.items() if p != b}),
                   compare(want, want | {"another/file": "0" * 64}))
        if [len(c) for c in control] != [1, 1, 1]: bad.append("control: a change of the files is not found")
    for b in bad: print("FAIL: " + b)
    print(f"{len(want)} files of {len(circuits)} circuits and of the helper listed, "
          f"{len(have)} there, {len(bad)} wrong")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
