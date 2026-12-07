import hashlib,re,sys
from pathlib import Path
logs=Path(sys.argv[1])
expected='[propext, Classical.choice, Quot.sound]'
for f,n in [('signatures.log',3),('axioms.log',20)]:
    lines=[l for l in (logs/f).read_text().splitlines() if 'depends on axioms' in l]
    assert len(lines)==n and all(l.rstrip().endswith(expected) for l in lines),f
audit=(logs/'audit.log').read_text()
flags=[l for l in audit.splitlines() if 'sorryAx/ofReduce' in l]
assert len(flags)==11 and all(l.rstrip().endswith(': []') for l in flags),'dependency flags'
assert re.search(r'^proje aksiyomlar.: \[\]\s*$',audit,re.M),'project axioms'
assert 'Lean default kernel accepts the solution' in (logs/'export-kernel.log').read_text()
assert 'Checked 23540 declarations with no errors' in (logs/'nanoda.log').read_text()
with (logs/'nexus_export.ndjson').open('rb') as f:
    digest=hashlib.file_digest(f,'sha256').hexdigest() if hasattr(hashlib,'file_digest') else hashlib.sha256(f.read()).hexdigest()
assert digest=='9fea698b657913f53b5bf4119d05795c2b19570398128b3f9af0b0d31d6a75b0',digest
print('All signature, axiom, audit, kernel and reference digest checks passed.')

