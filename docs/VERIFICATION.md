# Verification of ANNS Lean v0.55.0

Local verification on 18 December 2026 used Lean 4.37.0-rc1 with the [pinned dependencies](../lake-manifest.json). The [previous verification](VERIFICATION_054.md) records the v0.54.0 baseline.

| Check | Result |
| --- | ---: |
| Compiled library modules, including both roots | 5,940 |
| Chapter III modules replayed on this build | 27 |
| New Oka modules replayed on this build | 17 |
| Chapter III implementation modules matched to the earlier kernel replay | 905 |
| Indexed ANNS declarations typechecked | 30,019 |
| Distinct Chapter III declarations at 71 numbers | 3,011 |
| Declarations for 31 supplementary references | 715 |
| Example files checked on the current build | 137 |
| Examples with unchanged dependencies verified in v0.54.0 | 153 |
| Proof dependency tests | 226 |
| ANNS declarations audited | 71,683 |
| Oka declarations audited | 11,079 |
| Additional axioms | 0 |

[Verification report](../Verification/v0.55.0-2026-12-18.json) · [Build](../Verification/v0.55.0-build.log) · [Checks](../Verification/v0.55.0-checks.log) · [Kernel replay](../Verification/v0.55.0-replay.log)

## What was tested

The build ran in a separate directory with the pinned third-party packages and a copy of earlier build products for 5,350 unchanged modules. Their source files were matched against v0.54.0. The 587 new modules, `ANNS.ChapterIII` and the two library roots started without compiled outputs. Lake compiled 590 of the 5,940 library modules from source with warnings treated as errors.

The release build passed targeted kernel replay for 44 modules. These include the module of the first recommended declaration for each of III.2.1–26, the module defining the blow-up points, and all 17 new Oka modules. An attempt to replay Chapter III in one process exceeded the available memory. The [replay log](../Verification/v0.55.0-replay.log) records only the successful checks on this build.

For broader coverage, we checked the earlier kernel replay of 905 Chapter III implementation modules against the published sources. All 905 match byte for byte, including all 570 new ANNS modules. We matched 3,199 project sources including imports. Ten files from Chapters I and II differed only in line endings. The Lean compiler and nine dependency revisions agree. Three other Chapter III modules are unchanged from [v0.54.0](VERIFICATION_054.md). The checks archive contains the earlier replay log and source hashes in a separate `snapshot` directory.

The revised `Oka.lean` imports 33 modules directly and reaches 917. The previous 900 Oka sources are unchanged.

The 290 examples include 16 new files. The current build checked every new example and every example that imports a changed module, including indirect imports. For any remaining examples we matched the file and all imported project sources against [the previous verification](../Verification/v0.54.0-checks.log). The compiler, Lean options and external dependencies are unchanged. The [report](../Verification/v0.55.0-2026-12-18.json) lists both groups. The commands below run the complete example suite.

A separate Lake project tested 121 snippets using a local path dependency and the matching compiled libraries. These cover both library roots, the README and guide examples, all 71 numbered Chapter III entries, five earlier entries and all 31 supplementary references. Command-line lookup and the offline index agreed on the 3,012 citations at the 71 numbers. III.1.20 and III.1.22 share one declaration.

The [source catalog check](../Verification/Catalog.lean) includes 3,681 distinct declarations. The numbered index also retains two earlier declarations at III.1.18. The 226 proof dependency checks examine required and excluded dependencies in specific proofs.

The [axiom audit](../Verification/AxiomAudit.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. The [Chapter III graph check](../Verification/ClosureAudit.lean) also follows references from inductive types to all their constructors. For `PointBlowup.Points.outside`, Lean reports no axioms. The graph reaches `Points.above` and `Direction` through `Points` and returns the three permitted axioms. The verification script checks this single difference by name and by both sets of axioms. Both checks reject any other axiom.

Lean verifies the formal statements under their stated hypotheses. Their correspondence with [ANNS](source.json) requires separate mathematical review.

## Reproduce the checks

Use Git, Elan and Python 3.11 or later. In a fresh checkout, run

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
lake exe cache get
lake build --wfail
python3 scripts/verify.py --skip-build --jobs 3
python3 - <<'PY'
from pathlib import Path
import json, os, subprocess

report = json.loads(Path('Verification/v0.55.0-2026-12-18.json').read_bytes())
for name in report['replay_modules']:
    subprocess.run(['lake', 'env', 'leanchecker', '-v', name], check=True,
                   env=dict(os.environ, LEAN_NUM_THREADS='1'))
PY
```

For a smaller test, see [the individual examples](CHAPTER_III.md). To replay an individual module after building, run `lake env leanchecker -v ANNS.ChapterIII.OkaFirst`. Hosted CI has its own status.
