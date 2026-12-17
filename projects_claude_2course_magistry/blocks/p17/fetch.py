"""P17: freeze held-out articles by arXiv version and sha256. PDFs are not parsed or shown to any model."""
import hashlib
import json
import re
import time
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
# id: PhysLib modules citing it (physics articles, absent from thesis materials)
ARTICLES = {
    '1504.05593': 'StringTheory/FTheory/SU5',
    '0912.0853': 'Particles/SuperSymmetry/SU5/Potential.lean',
    '1705.04663': 'ProbabilisticTheory/LocalNet/Basic.lean',
    '1508.00920': 'Relativity/SL2C/Cover.lean',
}


def get(url):
    request = urllib.request.Request(url, headers={'User-Agent': 'article-hasher/1.0'})
    with urllib.request.urlopen(request, timeout=90) as response:
        return response.read()


rows = []
for ident, module in ARTICLES.items():
    page = get(f'https://arxiv.org/abs/{ident}').decode()
    version = max(map(int, re.findall(rf'{re.escape(ident)}v(\d+)', page)), default=1)
    title = re.search(r'<meta name="citation_title" content="([^"]*)"', page).group(1)
    time.sleep(3)
    data = get(f'https://arxiv.org/pdf/{ident}v{version}')
    assert data[:4] == b'%PDF', ident
    (HERE / 'pdf' / f'{ident}v{version}.pdf').write_bytes(data)
    rows.append(dict(arxiv=ident, version=version, title=title, sha256=hashlib.sha256(data).hexdigest(),
                     bytes=len(data), physlib_module=module, approved_by_human=False))
    time.sleep(3)
(HERE / 'heldout.jsonl').write_text(''.join(json.dumps(r, ensure_ascii=False) + '\n' for r in rows))
for r in rows:
    print(r['arxiv'], f"v{r['version']}", r['bytes'], r['title'])
