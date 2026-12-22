# Preserved external-project handoffs

## Ueda theory for smooth curves

[IV.8.13 and V.4.6](UEDA.md) use a [pinned source subset](UEDA_SOURCES.md) from the public supplement on singular curves. The build uses one copy of Siegel’s theorem in ANNS Chapter II.

## Chapter II §1 in ANNS Lean

ANNS Lean v0.72.0 includes the [proofs of II.1.1–7](SIEGEL.md). Use `import ANNS.ChapterII.Siegel` with the original `SiegelMajorant` namespace. No separate dependency is needed. See the [file hashes](SIEGEL_SOURCES.json) for the sources used in this integration and the [verification record](VERIFICATION.md) for the checks.

## Ueda/Siegel Round84

This historical record concerns the file `GITHUB_PUBLICATION_HANDOFF_ROUND84_JA.md` and the archive `ueda_github_handoff_round84.zip`. The ANNS distribution omits both artifacts.

| Artifact | SHA256 |
| --- | --- |
| Handoff note | `071710024df1ade46d417c355d1c4af48baa107045240c830673f7e8b84440a4` |
| Round84 ZIP | `ad67aecc3825690c8dc074eb503ffe2c80ac576e707a32bb4d38a8e23e7ceb9d` |

The archive contains 995 entries. All 994 files listed in its manifest were
checked against their supplied SHA256 values, and every extracted byte sequence
was checked against the ZIP. This establishes archive integrity. The supplied
610-module, 12,845-declaration verification record has not been independently
rerun as part of receiving the handoff.

Both projects use Lean 4.37.0-rc1 and their lockfiles fix mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the same revision as ANNS.
The table summarizes the scope of the archived statements.

| Candidate | Scope and conditions to preserve |
| --- | --- |
| SiegelMajorant | The source project for the [integrated proofs](SIEGEL.md) from Chapter II §1 |
| Analytic germs, Weierstrass preparation/division and Noetherianity | Distinguish the plane/surface statements in the snapshot from arbitrary-dimensional ANNS statements. The supplied proof chain addresses earlier named premises |
| `Normalization.reducedCurveNormalization_proved` | Proves the existing C12 `NormalizedCurve` contract, including its actual prime-germ one-point-fiber requirement. Its scope excludes arbitrary-dimensional normalization, the integral-closure universal property and classification of every minimal prime |
| Cartan/cohomology bridge | In this snapshot, input A03 is Cartan B for all coherent modules and positive cohomological degrees on Stein open subsets of C². See III.2.165(B), with the domain version III.2.162(B) |
| Compact curve topology | In this snapshot, input A04 supplies a finite simplicial complex and a homeomorphism for a compact complex analytic curve. See III.2.55 and Remark III.2.56 |

At the time of this snapshot the manuscript proof used A03 for Theorem 1.1 and A03 and A04 for Theorem 1.2. C12 itself used neither input. These historical names describe the archived proof. For current ANNS dependencies, consult the [active input registry](external-inputs.json).
