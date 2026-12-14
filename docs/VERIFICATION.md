# Verification record

## Current local release v0.49.0, 2026-12-14

A separate WSL verification directory uses the pinned dependencies and a copy of the v0.48.0 build cache. New and changed modules were built incrementally. The final run checks the complete library, 16,213 documented declarations, the 945 short lookups for 243 Chapter I items, all 189 examples and the transitive axiom allowlist. Compiler warnings fail the checks. The tested source hashes cover the catalog and examples.

See the [report](../Verification/v0.49.0-2026-12-14.json), [build](../Verification/v0.49.0-build.log), [checks](../Verification/v0.49.0-checks.log), [audit](../Verification/v0.49.0-axioms.log) and [Chapter I guide](CHAPTER_I.md). This was a local run using the project cache. The original run predated the private repository.

## Source snapshot

The original ZIP has SHA-256 c80abd8ca3389e0670e9f4a5f311035a5ee6a31cae14d4bd563693d53bdc66cd. All 2,841 files in the original hash table matched before publication preparation. Git normalizes CRLF line endings to LF, affecting 31 Lean files and one JSON file. The mathematical source text, toolchain and dependency versions are preserved. Documentation, license and citation metadata, index generators, search files and CI configuration are maintained separately. Only the verification records for v0.49.0 are included.

The original report covers the local snapshot. It does not certify the packaging changes or a fresh GitHub build.
