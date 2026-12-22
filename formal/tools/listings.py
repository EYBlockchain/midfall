#!/usr/bin/env python3
"""listings.py: do the listings of docs/design/ still quote the library?

Run from `formal/`. For each listing after `\\src{FILE}`, and for each left cell of a `reading` table, look the text up in
FILE (or, if FILE is a folder, in the files below it). Exit code 1 and a list if one is not there.

A listing is compared line by line: comments and blank lines are dropped on both sides. A line `...` is a cut, and so is a
line that starts a new declaration. What is between two cuts must be consecutive lines of one file; the last of them may
be the beginning of a line. A cell of a table is compared as one text, without regard to white space, comments dropped;
`...` is a cut. Listings after `\\srcold` and `\\srcprop` are not in the library and are counted only.
"""
import os, re, sys

DOC = 'docs/design'
LISTING = re.compile(r'\\(src|srcold)\{([^}]*)\}\s*\\begin\{(lean|yul)\}\n(.*?)\\end\{\3\}', re.S)
ALL = re.compile(r'\\begin\{lean\}')
PROPOSAL = re.compile(r'\\srcprop\s*\\begin\{lean\}')
READING = re.compile(r'\\begin\{reading\}\{([^}]*)\}(.*?)\\end\{reading\}', re.S)


def strip(text, lean):
    """The lines of `text` without comments, blank lines and trailing spaces."""
    out, depth = [], 0
    for line in text.split('\n'):
        kept, j = '', 0
        while j < len(line):
            if lean and depth == 0 and line.startswith('--', j):
                break
            if lean and line.startswith('/-', j):
                depth += 1; j += 2
            elif lean and depth and line.startswith('-/', j):
                depth -= 1; j += 2
            else:
                kept += line[j] if depth == 0 else ''
                j += 1
        if kept.strip():
            out.append(kept.rstrip())
    return out


_files = {}


def sources(path):
    """The stripped lines of the file, or of each file below the folder."""
    if path not in _files:
        names = [path] if os.path.isfile(path) else sorted(
            os.path.join(r, f) for r, _, fs in os.walk(path) for f in fs if f.endswith('.lean'))
        _files[path] = [strip(open(f, encoding='utf8').read(), f.endswith('.lean')) for f in names]
    return _files[path]


def chunks(lines):
    """Split at `...` and, for Lean, before each line that is not indented."""
    out, cur = [], []
    for line in lines:
        if line.strip() == '...':
            out.append(cur); cur = []
            continue
        if cur and line[0] not in ' \t|)]}':
            out.append(cur); cur = []
        cur.append(line)
    out.append(cur)
    return [c for c in out if c]


def squeeze(lines):
    return re.sub(r'\s+', '', '\n'.join(lines))


def quoted(chunk, source):
    # The indentation may differ by a constant; white space inside a line may not matter for aligned columns.
    n = len(chunk)
    want = [re.sub(r'\s+', ' ', l.strip()) for l in chunk]
    for i in range(len(source) - n + 1):
        if source[i].strip().split()[0] != want[0].split()[0]:
            continue
        have = [re.sub(r'\s+', ' ', l.strip()) for l in source[i:i + n]]
        if have[:-1] == want[:-1] and have[-1].startswith(want[-1]):
            return True
    return False


def unescape(cell):
    cell = cell.replace('\\textbackslash ', '\\').replace('\\^{}', '^').replace('\\~{}', '~')
    return re.sub(r'\\([{}_#%&$])', r'\1', cell)


def cells(body):
    """The first argument of each `\\rd{..}{..}`."""
    for m in re.finditer(r'\\rd\{', body):
        depth, j = 1, m.end()
        while depth:
            if body[j] == '\\':
                j += 2; continue
            depth += {'{': 1, '}': -1}.get(body[j], 0)
            j += 1
        yield body[m.end():j - 1]


def main():
    bad, count, cell_count, old = [], 0, 0, 0
    for name in sorted(os.listdir(DOC)):
        if not name.endswith('.tex'):
            continue
        text = open(os.path.join(DOC, name), encoding='utf8').read()
        found = list(LISTING.finditer(text))
        for m in found:
            kind, path, lang, body = m.groups()
            if kind == 'srcold':
                old += 1
                continue
            count += 1
            where = f'{name}:{text.count(chr(10), 0, m.start()) + 1}'
            if not os.path.exists(path):
                bad.append(f'{where}: no such file: {path}')
                continue
            for c in chunks(strip(body, lang == 'lean')):
                if not any(quoted(c, s) for s in sources(path)):
                    bad.append(f'{where}: not in {path}:\n' + '\n'.join('      ' + l for l in c[:6]))
        proposals = len(PROPOSAL.findall(text))
        old += proposals
        total = len(ALL.findall(text))
        named = sum(1 for m in found if m.group(3) == 'lean') + proposals
        if total != named:
            bad.append(f'{name}: {total - named} Lean listing(s) without a source')
        for m in READING.finditer(text):
            path = m.group(1)
            where = f'{name}:{text.count(chr(10), 0, m.start()) + 1}'
            if not os.path.exists(path):
                bad.append(f'{where}: no such file: {path}')
                continue
            whole = [squeeze(s) for s in sources(path)]
            for cell in cells(m.group(2)):
                cell_count += 1
                for part in unescape(cell).split('...'):
                    want = re.sub(r'\s+', '', part)
                    if not any(want in w for w in whole):
                        bad.append(f'{where}: not in {path}:\n      {part.strip()}')
    print(f'{count} listings and {cell_count} table cells compared with the library; '
          f'{old} listings of old code or of proposals not compared')
    for b in bad:
        print('  ' + b)
    if bad:
        sys.exit(f'{len(bad)} do not match')
    print('all quoted as they are')


if __name__ == '__main__':
    main()
