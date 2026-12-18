# Scope and next steps

The [numbered catalog](THEOREM_INDEX.md) records the status of each entry in Chapters I–III of ANNS v1.2. The [summary](coverage-summary.json) gives the counts for this snapshot. Earlier progress reports describe the state of the library at the time of writing.

## Version 0.59.0

Seven entries on [divisors and resolution](CHAPTER_III.md) bring the numbered total to 490. The [offline finder](search.html) lists 504 results, including the Riemann supplement and 13 selected Oka results.

[Oka 0.750.0](OKA.md) added 243 modules in v0.58.0. The [bilingual selection](OKA_INDEX.md) and offline finder cover 13 results, including top-degree base change and interpolation. The original Oka imports are unchanged.

The [triangulation theorem for compact Riemann surfaces](RIEMANN.md) and the [finite good cover example](../Examples/RiemannFinite.lean) were added in v0.57.0. The bilingual search index lists the theorem as a supplement. The general triangulation input in III.2.55 remains open.

- [Chapter I](CHAPTER_I_LOOKUP.en.md) covers all 236 numbered items and 7 end exercises.
- [Chapter II](CHAPTER_II_LOOKUP.en.md) covers §§2–3 and the three end exercises. Seven entries on Siegel's theorem in §1 belong to a separate project.
- The [assumptions](ASSUMPTIONS.md) and [verification record](VERIFICATION.md) document the hypotheses and checks. Please report any discrepancy between a Lean statement and the lecture notes with the ANNS number and the full Lean name.

## Chapter III

[Chapter III](CHAPTER_III.md) covers III.1.1–45 and III.2.1–72, 163, 164 and 169. The [supplement](CHAPTER_III_SUPPLEMENT.md) links 48 formulas and five passages to Lean declarations. III.1.37 covers the mathematical statements around (135). The [assumptions](ASSUMPTIONS.md) describe the four conditional entries III.2.55, 57, 71 and 72. The principalization input for III.2.71 suffices for the general gradient inequality in III.2.57 and formula (164).

The next gap in §2 is III.2.73 on a log resolution of a cusp. III.2.163–164 and 169 are already included. For III.2.67 the comparison of Cartier and Weil divisors is restricted to complex manifolds. The index-two example in III.2.68 explains the obstruction at a singularity. III.3.2 remains partial. A further 166 catalog entries have no coverage claim.

Oka’s second coherence theorem (III.2.163) and Grauert’s direct image theorem (III.2.169) now have statements for ANNS complex spaces. The [bundled Oka library](OKA.md) provides related results for other entries of §2.11. Matching those entries requires comparing definitions and hypotheses, including the domains in III.2.162, Cartan A and B on possibly nonreduced Stein spaces in III.2.165 and the normalization in III.2.167. For Cartan B, compare sheaf cohomology in II.3.61 with the cohomology of the underlying sheaf of abelian groups.
