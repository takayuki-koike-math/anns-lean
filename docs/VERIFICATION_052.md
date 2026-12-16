# Verification of ANNS Lean v0.52.0

The release covers [Chapter I](CHAPTER_I_LOOKUP.en.md) and [Chapter II §§2–3 and its end exercises](CHAPTER_II_LOOKUP.en.md). The seven Siegel entries in Chapter II §1 belong to a separate project. Lean checks the formal statements under their hypotheses. Please review [the assumptions](ASSUMPTIONS.md) and the correspondence with the lecture notes before reuse.

## Source verification on 16 December 2026

| Local check | Result |
| --- | ---: |
| Library modules under `ANNS/` | 4,115 |
| Documented declarations in the catalog | 24,626 |
| Short citations in Chapters I and II | 945 + 2,955 |
| Example files checked | 264 |
| ANNS declarations audited for transitive axiom dependencies | 62,451 |
| Axioms beyond the allowlist | 0 |

[Report](../Verification/v0.52.0-2026-12-16.json) · [Build log](../Verification/v0.52.0-build.log) · [Checks](../Verification/v0.52.0-checks.log) · [Axiom audit](../Verification/v0.52.0-axioms.log)

The original run used an incremental WSL build. A second run started without ANNS build products, shared the pinned dependencies and rebuilt subsequent additions incrementally. The report records both runs. The audit permits `propext`, `Classical.choice` and `Quot.sound`. Additional hypotheses in a theorem's type are distinct from global axioms.

The report's 4,445 source hashes identify the original development package. Its ZIP has SHA-256 `1399d696d121974e0573e0df7d54422072ea0630b96fd3c923af741a36b86c7b`. All Lean sources, examples, Lean verification files, toolchain and Lake configuration agree with that snapshot after LF normalization. The GitHub edition updates the documentation, English and Japanese search, catalog scripts, citation and license files, and workflow. The report's historical filenames and hashes refer to the development snapshot. Only verification logs for this version are included.

## Reproduce the checks

Use a clean checkout with Git, Elan and Python 3.11 or later. The [toolchain](../lean-toolchain) selects Lean 4.37.0-rc1. The [manifest](../lake-manifest.json) pins all nine dependencies. Run the following commands from the repository root.

```sh
python3 scripts/verify.py --metadata-only
python3 scripts/search_index.py --check
lake exe cache get
lake build --wfail
python3 scripts/verify.py --skip-build --jobs 3
```

The metadata check regenerates the catalog in memory, checks entry points and scans the source for proof shortcuts. Use `--skip-build` only immediately after a successful build. The last command checks the catalog declarations, the chapter citations and the examples with warnings treated as errors, then audits axiom dependencies. Reduce `--jobs` on machines with limited memory. Local results are independent of any hosted CI run.
