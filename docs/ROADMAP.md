# Scope and next steps

The [numbered catalog](THEOREM_INDEX.md) records the status of each entry in Chapters I–III of ANNS v1.2. The [summary](coverage-summary.json) gives the counts for this snapshot. Earlier progress reports describe the state of the library at the time of writing.

## Version 0.52.0

- [Chapter I](CHAPTER_I_LOOKUP.en.md) covers all 236 numbered items and 7 end exercises.
- [Chapter II](CHAPTER_II_LOOKUP.en.md) covers §§2–3 and the three end exercises. Seven entries on Siegel's theorem in §1 belong to a separate project.
- The [assumptions](ASSUMPTIONS.md) and [verification record](VERIFICATION.md) document the hypotheses and checks. Please report any discrepancy between a Lean statement and the lecture notes with the ANNS number and the full Lean name.

## Chapter III

III.1.18 and III.3.2 have partial formalizations. The 285 other entries in the chapter remain open in this snapshot. The Oka library is separate from this release.

The first planned comparison is between coherence as defined in III.1.36 and the condition on kernels of maps from finite free sheaves. The stalk calculations in II.3.58 will help test the correspondence for Oka’s first coherence theorem (III.1.41).

For III §2.11 the comparison should cover pseudoconvex domains in III.2.162, ideal sheaves on general complex spaces in III.2.163, Cartan A and B on possibly nonreduced Stein spaces in III.2.165, the normalization map in III.2.167 and higher direct images under proper holomorphic maps in III.2.169. For Cartan B, compare sheaf cohomology in II.3.61 with the cohomology of the underlying sheaf of abelian groups.
