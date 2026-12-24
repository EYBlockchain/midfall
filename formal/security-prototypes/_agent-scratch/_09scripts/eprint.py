import sys, re, html, subprocess
for pid in sys.argv[1:]:
    url = "https://eprint.iacr.org/" + pid
    t = subprocess.run(["curl","-sS","-m","30","-L","-A","Mozilla/5.0 (research-client)",url],capture_output=True,text=True).stdout
    ti = re.search(r'<title>(.*?)</title>', t, re.S)
    au = re.findall(r'<meta name="citation_author" content="(.*?)"', t)
    dt = re.search(r'<meta name="citation_publication_date" content="(.*?)"', t)
    ab = re.search(r'<h5 class="mt-3">Abstract</h5>\s*<p[^>]*>(.*?)</p>', t, re.S)
    pub = re.search(r'Publication info</dt>\s*<dd>(.*?)</dd>', t, re.S)
    note = re.search(r'<dt>Note</dt>\s*<dd[^>]*>(.*?)</dd>', t, re.S)
    print("=====", url)
    print("TITLE:", html.unescape(ti.group(1)).strip() if ti else None)
    print("AUTHORS:", ", ".join(au))
    print("DATE:", dt.group(1) if dt else None)
    print("PUB:", re.sub(r'<[^>]+>','',html.unescape(pub.group(1))).strip() if pub else None)
    print("NOTE:", re.sub(r'<[^>]+>','',html.unescape(note.group(1))).strip()[:600] if note else None)
    print("ABSTRACT:", re.sub(r'<[^>]+>','',html.unescape(ab.group(1))).strip() if ab else t[:300])
