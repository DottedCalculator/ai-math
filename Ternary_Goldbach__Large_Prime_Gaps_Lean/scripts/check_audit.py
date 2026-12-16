"""Fail on unexpected dependencies, including sorryAx and compiler evaluation."""
from pathlib import Path
import re

needed = set(re.findall(r"^#print axioms (\S+)", Path('Audit.lean').read_text(), re.M))
log = Path('.lake/audit.log').read_text()
for name, ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", log):
    actual = {x.strip() for x in ax.split(',')}
    if actual - {'propext', 'Quot.sound', 'Classical.choice'}:
        raise SystemExit(f'{name}: unexpected axioms {actual}')
    needed.discard(name)
if needed:
    raise SystemExit(f'Missing axiom reports: {needed}')
print('Axiom audit passed. Inspect the theorem types above for explicit hypotheses.')
