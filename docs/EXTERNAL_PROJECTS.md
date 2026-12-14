# Preserved external-project handoffs

## Ueda/Siegel Round84

The user supplied `GITHUB_PUBLICATION_HANDOFF_ROUND84_JA.md` and
`ueda_github_handoff_round84.zip`. Both originals and a checked extracted snapshot
are preserved in the working project's handoff archive, independently of their
former Desktop location. They are not included in the ANNS source ZIP.

| Artifact | SHA256 |
| --- | --- |
| Handoff note | `071710024df1ade46d417c355d1c4af48baa107045240c830673f7e8b84440a4` |
| Round84 ZIP | `ad67aecc3825690c8dc074eb503ffe2c80ac576e707a32bb4d38a8e23e7ceb9d` |

The archive contains 995 entries. All 994 files listed in its manifest were
checked against their supplied SHA256 values, and every extracted byte sequence
was checked against the ZIP. This establishes archive integrity; the supplied
610-module, 12,845-declaration verification record has not been independently
rerun as part of receiving the handoff.

Both projects use Lean 4.37.0-rc1 and their lockfiles fix mathlib to
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the same revision as ANNS.
The source snapshot therefore supplies candidates for direct reuse after their
exact statements and dependency closures are checked.

| Candidate | Scope and conditions to preserve |
| --- | --- |
| SiegelMajorant | Source for the separately maintained II §1 project; add an optional adapter only after matching its exact API to the numbered statements |
| Analytic germs, Weierstrass preparation/division and Noetherianity | Distinguish the plane/surface statements in the snapshot from arbitrary-dimensional ANNS statements; discharge the older named premises through the supplied proof chain |
| `Normalization.reducedCurveNormalization_proved` | Proves the existing C12 `NormalizedCurve` contract, including its actual prime-germ one-point-fiber requirement; does not claim arbitrary-dimensional normalization, the integral-closure universal property or classification of every minimal prime |
| Cartan/cohomology bridge | Remaining input A03 is Cartan B for all coherent modules and positive cohomological degrees on Stein open subsets of C²; source correspondence III.2.165(B), with the domain version III.2.162(B) |
| Compact curve topology | Remaining input A04 supplies a finite simplicial complex and a homeomorphism for a compact complex analytic curve; source correspondence III.2.55 and Remark III.2.56 |

The supplied current manuscript endpoints use A03 for Theorem 1.1, and A03/A04
for Theorem 1.2. C12 itself has neither input. These are claims and recorded
audits of the external project, not newly completed ANNS catalog entries.
No Round84 theorem has yet been imported by the ANNS library, and its
[active input registry](external-inputs.json) remains separate.

The snapshot records the code-license/publication decision as outstanding.
Its publication instructions are preserved as source information; this handoff
does not report a GitHub or arXiv upload.
