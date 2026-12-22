# Chapter II by number

[日本語](CHAPTER_II_LOOKUP.md) · [All chapters](THEOREM_INDEX.md)

Select a number for the scope and a declaration for its source. Pages refer to the printed notes.
The headings summarize each topic. The Appendix column points to solutions.

Lean checked the proofs for 107 entries. The other 27 record definitions or conventions.
Check the match with the original statement separately.

This table covers all of Chapter II and its end exercises. To find [Siegel’s majorant theorem, II.1.1](https://tkoike.com/lecture/komaba2026/ANNS_v1_2.pdf#page=225) on p. 207, search the lecture notes for `Siegel` or `優収束`. Use `import ANNS.ChapterII.Siegel` for II.1.1–7. See the [example](../Examples/Siegel.lean).
In the repository root, run `python3 scripts/lookup.py II.3.65 --lean --limit 3` for a short example.


## §1

| ANNS | Topic | Page | Appendix | Example declaration |
| --- | --- | ---: | ---: | --- |
| [II.1.1](THEOREM_INDEX.md#ii-1-1) | Siegel’s majorant theorem | 207 | — | [`SiegelMajorant.theorem_II_1_1`](../ANNS/ChapterII/Siegel/SiegelMajorantTheorem.lean#L169) |
| [II.1.2](THEOREM_INDEX.md#ii-1-2) | Recursion for the coefficients of the formal solution | 207 | — | [`SiegelMajorant.complex_formal_equation_iff_recurrence`](../ANNS/ChapterII/Siegel/ComplexFormalEquation.lean#L243) |
| [II.1.3](THEOREM_INDEX.md#ii-1-3) | Reduction of the majorant problem to M = R = 1 | 209 | — | [`SiegelMajorant.remark_II_1_3`](../ANNS/ChapterII/Siegel/Remarks.lean#L52) |
| [II.1.4](THEOREM_INDEX.md#ii-1-4) | Siegel’s combinatorial inequality | 210 | — | [`SiegelMajorant.lemma_II_1_4`](../ANNS/ChapterII/Siegel/LemmaII1_4.lean#L137) |
| [II.1.5](THEOREM_INDEX.md#ii-1-5) | Comparison of the formal coefficients with a majorant series | 212 | — | [`SiegelMajorant.lemma_II_1_5`](../ANNS/ChapterII/Siegel/Remarks.lean#L118) |
| [II.1.6](THEOREM_INDEX.md#ii-1-6) | Reciprocal products along a decreasing sequence | 212 | — | [`SiegelMajorant.lemma_II_1_6`](../ANNS/ChapterII/Siegel/LemmaII1_6.lean#L107) |
| [II.1.7](THEOREM_INDEX.md#ii-1-7) | Exponential bound for the recursive majorant | 214 | — | [`SiegelMajorant.lemma_II_1_7`](../ANNS/ChapterII/Siegel/LemmaII1_7.lean#L179) |

## §2

| ANNS | Topic | Page | Appendix | Example declaration |
| --- | --- | ---: | ---: | --- |
| [II.2.1](THEOREM_INDEX.md#ii-2-1) | Signs of eigenvectors for the largest eigenvalue | 219 | — | [`ANNS.ChapterII.lemma_2_1`](../ANNS/ChapterII/GraphSpectral.lean#L126) |
| [II.2.2](THEOREM_INDEX.md#ii-2-2) | Largest eigenvalue of a graph matrix and positive real and integer solutions | 219 | — | [`ANNS.ChapterII.proposition_2_2_integer`](../ANNS/ChapterII/GraphInteger.lean#L166) |
| [II.2.3](THEOREM_INDEX.md#ii-2-3) | Elementary proofs of the sign and integer solution criteria for graph matrices | 219 | 871 | [`ANNS.ChapterII.mini_exercise_2_3_sign`](../ANNS/ChapterII/GraphElementary.lean#L74) |
| [II.2.4](THEOREM_INDEX.md#ii-2-4) | Sign criterion via a positive diagonal shift | 219 | 871 | [`ANNS.ChapterII.mini_exercise_2_4_integer`](../ANNS/ChapterII/GraphShiftExercises.lean#L186) |
| [II.2.5](THEOREM_INDEX.md#ii-2-5) | Perron–Frobenius theorem for symmetric nonnegative matrices | 220 | — | [`ANNS.ChapterII.theorem_2_5`](../ANNS/ChapterII/PerronFrobenius.lean#L122) |

## §3

| ANNS | Topic | Page | Appendix | Example declaration |
| --- | --- | ---: | ---: | --- |
| [II.3.1](THEOREM_INDEX.md#ii-3-1) | Definition · Opposite categories | 223 | — | [`ANNS.ChapterII.example_3_1`](../ANNS/ChapterII/OppositeExercises.lean#L25) |
| [II.3.2](THEOREM_INDEX.md#ii-3-2) | Category axioms for the opposite category and contravariance | 223 | 872 | [`ANNS.ChapterII.mini_exercise_3_2`](../ANNS/ChapterII/OppositeExercises.lean#L44) |
| [II.3.3](THEOREM_INDEX.md#ii-3-3) | Definition · Isomorphisms and uniqueness of inverses | 224 | — | [`ANNS.ChapterII.definition_3_3`](../ANNS/ChapterII/IsomorphismCriteria.lean#L20) |
| [II.3.4](THEOREM_INDEX.md#ii-3-4) | Isomorphism criteria for abelian groups and modules | 224 | — | [`ANNS.ChapterII.remark_3_4_ab`](../ANNS/ChapterII/IsomorphismCriteria.lean#L31) |
| [II.3.5](THEOREM_INDEX.md#ii-3-5) | Identity functor | 226 | — | [`ANNS.ChapterII.example_3_5`](../ANNS/ChapterII/BasicFunctors.lean#L20) |
| [II.3.6](THEOREM_INDEX.md#ii-3-6) | Forgetful functor | 226 | — | [`ANNS.ChapterII.example_3_6_grp`](../ANNS/ChapterII/BasicFunctors.lean#L26) |
| [II.3.7](THEOREM_INDEX.md#ii-3-7) | Cohomology functor | 226 | — | [`ANNS.ChapterII.example_3_7`](../ANNS/ChapterII/CochainFunctors.lean#L19) |
| [II.3.8](THEOREM_INDEX.md#ii-3-8) | Diagrams and transition maps for partially ordered sets | 227 | — | [`ANNS.ChapterII.example_3_8`](../ANNS/ChapterII/BasicFunctors.lean#L37) |
| [II.3.9](THEOREM_INDEX.md#ii-3-9) | Covariant and contravariant Hom functors | 227 | — | [`ANNS.ChapterII.example_3_9_covariant`](../ANNS/ChapterII/BasicFunctors.lean#L45) |
| [II.3.10](THEOREM_INDEX.md#ii-3-10) | Natural transformation induced by the differential | 228 | — | [`ANNS.ChapterII.example_3_10`](../ANNS/ChapterII/CochainFunctors.lean#L31) |
| [II.3.11](THEOREM_INDEX.md#ii-3-11) | Evaluation on the generators of a free module as a natural isomorphism | 229 | — | [`ANNS.ChapterII.remark_3_11`](../ANNS/ChapterII/FreeEvaluationIso.lean#L20) |
| [II.3.12](THEOREM_INDEX.md#ii-3-12) | Definition · Universal arrows and unique factorization | 230 | — | [`ANNS.ChapterII.UniversalFrom`](../ANNS/ChapterII/UniversalMorphisms.lean#L20) |
| [II.3.13](THEOREM_INDEX.md#ii-3-13) | Uniqueness of universal arrows up to unique isomorphism | 231 | — | [`ANNS.ChapterII.proposition_3_13`](../ANNS/ChapterII/UniversalMorphisms.lean#L58) |
| [II.3.14](THEOREM_INDEX.md#ii-3-14) | Yoneda lemma and naturality | 232 | — | [`ANNS.ChapterII.theorem_3_14`](../ANNS/ChapterII/Yoneda.lean#L21) |
| [II.3.15](THEOREM_INDEX.md#ii-3-15) | Constructing adjoint functors from universal arrows | 234 | — | [`ANNS.ChapterII.proposition_3_15_adjunction`](../ANNS/ChapterII/UniversalAdjunction.lean#L58) |
| [II.3.16](THEOREM_INDEX.md#ii-3-16) | Definition · Adjunctions and universal arrows | 235 | — | [`ANNS.ChapterII.adjunction_universalFrom`](../ANNS/ChapterII/AdjunctionUniversal.lean#L18) |
| [II.3.17](THEOREM_INDEX.md#ii-3-17) | Adjunction between the free module and forgetful functors | 236 | — | [`ANNS.ChapterII.example_3_17`](../ANNS/ChapterII/FreeModuleAdjunction.lean#L23) |
| [II.3.18](THEOREM_INDEX.md#ii-3-18) | Definition · Directed sets and cofinal subsets | 237 | — | [`ANNS.ChapterII.CofinalIndices`](../ANNS/ChapterII/DirectedIndices.lean#L24) |
| [II.3.19](THEOREM_INDEX.md#ii-3-19) | Definition · Direct and inverse systems and cofinality | 237 | — | [`ANNS.ChapterII.InductiveSystem`](../ANNS/ChapterII/IndexSystemFunctors.lean#L21) |
| [II.3.20](THEOREM_INDEX.md#ii-3-20) | Neighborhood bases and cofinality | 238 | — | [`ANNS.ChapterII.FundamentalNeighborhoodSystem`](../ANNS/ChapterII/NeighborhoodIndices.lean#L58) |
| [II.3.21](THEOREM_INDEX.md#ii-3-21) | Definition · Filtered and cofiltered categories | 239 | — | [`ANNS.ChapterII.CofilteredIndexCategory`](../ANNS/ChapterII/DirectedIndices.lean#L76) |
| [II.3.22](THEOREM_INDEX.md#ii-3-22) | Local smallness of functor categories | 241 | — | [`ANNS.ChapterII.remark_3_22`](../ANNS/ChapterII/LimitUniversalArrows.lean#L20) |
| [II.3.23](THEOREM_INDEX.md#ii-3-23) | Definition · Limits and colimits as universal arrows for the diagonal functor | 241 | — | [`ANNS.ChapterII.definition_3_23_limit`](../ANNS/ChapterII/LimitUniversalArrows.lean#L30) |
| [II.3.24](THEOREM_INDEX.md#ii-3-24) | Definition · Finite presentations of categories and congruences on paths | 244 | — | [`ANNS.ChapterII.definition_3_24`](../ANNS/ChapterII/FinitePresentations.lean#L27) |
| [II.3.25](THEOREM_INDEX.md#ii-3-25) | Presentations of the walking arrow, loops, inverse loops and finite categories | 244 | — | [`ANNS.ChapterII.example_3_25_arrow`](../ANNS/ChapterII/WalkingArrowPaths.lean#L65) |
| [II.3.26](THEOREM_INDEX.md#ii-3-26) | Limits and colimits via initial and terminal objects, directed sets with a greatest element | 246 | 873 | [`ANNS.ChapterII.mini_exercise_3_26_i`](../ANNS/ChapterII/EndpointLimits.lean#L24) |
| [II.3.27](THEOREM_INDEX.md#ii-3-27) | Kernels and cokernels of module homomorphisms | 247 | — | [`ANNS.ChapterII.example_3_27_cokernel`](../ANNS/ChapterII/ModuleKernelExamples.lean#L27) |
| [II.3.28](THEOREM_INDEX.md#ii-3-28) | An equalizer that does not exist in the category of smooth manifolds | 247 | — | [`ANNS.ChapterII.example_3_28`](../ANNS/ChapterII/SmoothEqualizer.lean#L76) |
| [II.3.29](THEOREM_INDEX.md#ii-3-29) | Lifting coordinate axes and the tangent space obstruction to an equalizer | 247 | 875 | [`ANNS.ChapterII.mini_exercise_3_29`](../ANNS/ChapterII/SmoothEqualizer.lean#L60) |
| [II.3.30](THEOREM_INDEX.md#ii-3-30) | Fiber products of modules | 247 | — | [`ANNS.ChapterII.example_3_30`](../ANNS/ChapterII/ModuleFiberProduct.lean#L48) |
| [II.3.31](THEOREM_INDEX.md#ii-3-31) | Products of sets, topological spaces, groups and modules | 248 | — | [`ANNS.ChapterII.example_3_31`](../ANNS/ChapterII/BinaryUniversalExamples.lean#L20) |
| [II.3.32](THEOREM_INDEX.md#ii-3-32) | Coproducts of sets and their universal property | 248 | — | [`ANNS.ChapterII.example_3_32`](../ANNS/ChapterII/BinaryUniversalExamples.lean#L39) |
| [II.3.33](THEOREM_INDEX.md#ii-3-33) | Direct sums and products, finite biproducts and uncountably many integer sequences | 249 | — | [`ANNS.ChapterII.example_3_33_prod`](../ANNS/ChapterII/DirectSumComparison.lean#L23) |
| [II.3.34](THEOREM_INDEX.md#ii-3-34) | Iterated limits and iterated colimits over product categories | 249 | — | [`ANNS.ChapterII.proposition_3_34_colimit`](../ANNS/ChapterII/Limits.lean#L34) |
| [II.3.35](THEOREM_INDEX.md#ii-3-35) | Filtered colimits commute with finite limits | 250 | — | [`ANNS.ChapterII.proposition_3_35`](../ANNS/ChapterII/Limits.lean#L150) |
| [II.3.36](THEOREM_INDEX.md#ii-3-36) | Preservation of limits and colimits by adjoint functors | 250 | — | [`ANNS.ChapterII.proposition_3_36_i`](../ANNS/ChapterII/Adjunctions.lean#L19) |
| [II.3.37](THEOREM_INDEX.md#ii-3-37) | Direct and inverse images on power sets, their adjunction and counterexamples | 252 | 876 | [`ANNS.ChapterII.mini_exercise_3_37_i`](../ANNS/ChapterII/SetAdjunctionExercise.lean#L42) |
| [II.3.38](THEOREM_INDEX.md#ii-3-38) | Definition · Left exact, right exact and exact functors via short exact sequences | 253 | — | [`ANNS.ChapterII.LeftExact`](../ANNS/ChapterII/ExactnessCriteria.lean#L19) |
| [II.3.39](THEOREM_INDEX.md#ii-3-39) | Additivity from split short exact sequences | 254 | — | [`ANNS.ChapterII.remark_3_39_left`](../ANNS/ChapterII/ExactnessCriteria.lean#L23) |
| [II.3.40](THEOREM_INDEX.md#ii-3-40) | Exactness and finite limits and colimits | 254 | — | [`ANNS.ChapterII.proposition_3_40_exact`](../ANNS/ChapterII/Adjunctions.lean#L39) |
| [II.3.41](THEOREM_INDEX.md#ii-3-41) | Tensor–Hom adjunction and limits | 255 | — | [`ANNS.ChapterII.example_3_41_adj`](../ANNS/ChapterII/TensorHomLimits.lean#L26) |
| [II.3.42](THEOREM_INDEX.md#ii-3-42) | Pointwise short exact sequences of diagrams and their limits and colimits | 255 | — | [`ANNS.ChapterII.pointwise_shortExact`](../ANNS/ChapterII/ExactDiagramLimits.lean#L21) |
| [II.3.43](THEOREM_INDEX.md#ii-3-43) | Exactness of filtered colimits | 256 | — | [`ANNS.ChapterII.proposition_3_43`](../ANNS/ChapterII/ExactDiagramLimits.lean#L42) |
| [II.3.44](THEOREM_INDEX.md#ii-3-44) | Cohomology commutes with filtered colimits | 256 | — | [`ANNS.ChapterII.corollary_3_44`](../ANNS/ChapterII/FilteredCohomology.lean#L32) |
| [II.3.45](THEOREM_INDEX.md#ii-3-45) | Completeness and cocompleteness of modules and complexes, AB3 and AB3* | 256 | — | [`ANNS.ChapterII.remark_3_45_modules`](../ANNS/ChapterII/ModuleDiagramCompleteness.lean#L19) |
| [II.3.46](THEOREM_INDEX.md#ii-3-46) | Definition · Right derived functors via injective resolutions and independence of the resolution | 258 | — | [`ANNS.ChapterII.definition_3_46`](../ANNS/ChapterII/DerivedFunctorBasics.lean#L20) |
| [II.3.47](THEOREM_INDEX.md#ii-3-47) | Long exact sequence of right derived functors and naturality of connecting maps | 258 | — | [`ANNS.ChapterII.proposition_3_47_i`](../ANNS/ChapterII/DerivedFunctorBasics.lean#L39) |
| [II.3.48](THEOREM_INDEX.md#ii-3-48) | Definition · Vanishing of higher derived functors on acyclic and injective objects | 259 | — | [`ANNS.ChapterII.definition_3_48`](../ANNS/ChapterII/DerivedFunctorBasics.lean#L48) |
| [II.3.49](THEOREM_INDEX.md#ii-3-49) | Acyclicity theorem and naturality of the comparison isomorphism | 259 | — | [`ANNS.ChapterII.proposition_3_49`](../ANNS/ChapterII/AcyclicResolution.lean#L53) |
| [II.3.50](THEOREM_INDEX.md#ii-3-50) | Definition · Presheaves, restriction maps and gluing of sections | 261 | — | [`ANNS.ChapterII.definition_3_50`](../ANNS/ChapterII/PresheafGluing.lean#L20) |
| [II.3.51](THEOREM_INDEX.md#ii-3-51) | Sections over the empty set | 262 | — | [`ANNS.ChapterII.remark_3_51`](../ANNS/ChapterII/PresheafGluing.lean#L35) |
| [II.3.52](THEOREM_INDEX.md#ii-3-52) | Sheaf condition via products and an equalizer | 262 | — | [`ANNS.ChapterII.remark_3_52`](../ANNS/ChapterII/PresheafGluing.lean#L42) |
| [II.3.53](THEOREM_INDEX.md#ii-3-53) | Fully faithful embedding of sheaves into presheaves | 263 | — | [`ANNS.ChapterII.remark_3_53`](../ANNS/ChapterII/PresheafGluing.lean#L46) |
| [II.3.54](THEOREM_INDEX.md#ii-3-54) | Constant presheaves and sheaves of locally constant functions | 263 | — | [`ANNS.ChapterII.example_3_54`](../ANNS/ChapterII/ConstantGluingObstruction.lean#L26) |
| [II.3.55](THEOREM_INDEX.md#ii-3-55) | Stalk of holomorphic functions at the origin and convergent power series | 264 | — | [`ANNS.ChapterII.example_3_55`](../ANNS/ChapterII/HolomorphicStalkAtOrigin.lean#L18) |
| [II.3.56](THEOREM_INDEX.md#ii-3-56) | Universal property of sheafification and isomorphisms on stalks | 264 | — | [`ANNS.ChapterII.proposition_3_56`](../ANNS/ChapterII/SheafificationStalkIso.lean#L23) |
| [II.3.57](THEOREM_INDEX.md#ii-3-57) | Recovering a sheaf from continuous sections of its étalé space | 265 | — | [`ANNS.ChapterII.remark_3_57`](../ANNS/ChapterII/EtaleSectionEquivalence.lean#L26) |
| [II.3.58](THEOREM_INDEX.md#ii-3-58) | Abelian category of sheaves of modules and stalkwise exactness | 266 | — | [`ANNS.ChapterII.SheafModules.cokernelStalkIso`](../ANNS/ChapterII/SheafModuleCriteria.lean#L31) |
| [II.3.59](THEOREM_INDEX.md#ii-3-59) | Subobjects as subsheaves | 266 | — | [`ANNS.ChapterII.remark_3_59`](../ANNS/ChapterII/SubsheafImages.lean#L20) |
| [II.3.60](THEOREM_INDEX.md#ii-3-60) | Stalks, local lifts and failure of surjectivity on global sections | 267 | — | [`ANNS.ChapterII.AnnularExponential.remark_3_60_counterexample`](../ANNS/ChapterII/ExponentialNotSurjective.lean#L50) |
| [II.3.61](THEOREM_INDEX.md#ii-3-61) | Definition · Sheaf cohomology as the right derived functors of sections | 268 | — | [`ANNS.ChapterII.sheafCohomology`](../ANNS/ChapterII/SheafCohomology.lean#L28) |
| [II.3.62](THEOREM_INDEX.md#ii-3-62) | Definition · Flabby, soft and fine sheaves and sections over closed sets | 269 | — | [`ANNS.ChapterII.SheafModules.IsFlabby`](../ANNS/ChapterII/FlabbyModuleSheaves.lean#L25) |
| [II.3.63](THEOREM_INDEX.md#ii-3-63) | Acyclicity of flabby, soft and fine sheaves and modules over soft sheaves of rings | 270 | — | [`ANNS.ChapterII.SheafModules.proposition_3_63_i`](../ANNS/ChapterII/FlabbyAcyclic.lean#L73) |
| [II.3.64](THEOREM_INDEX.md#ii-3-64) | Modules over sheaves of continuous or smooth functions and partitions of unity | 270 | — | [`ANNS.ChapterII.FunctionRegularity.example_3_64_continuous`](../ANNS/ChapterII/ContinuousModulesFine.lean#L66) |
| [II.3.65](THEOREM_INDEX.md#ii-3-65) | Comparing resolutions by differential forms and currents | 271 | — | [`ANNS.ChapterII.LocalDeRham.formula85`](../ANNS/ChapterII/LocalDRFormula85.lean#L33) |
| [II.3.66](THEOREM_INDEX.md#ii-3-66) | Restriction of scalars and termwise acyclicity of resolutions | 272 | — | [`ANNS.ChapterII.LocalDeRham.remark_3_66_forms`](../ANNS/ChapterII/LocalDRAdditive.lean#L34) |
| [II.3.67](THEOREM_INDEX.md#ii-3-67) | Mayer–Vietoris long exact sequence for sheaves of modules and the sign of the connecting map | 273 | — | [`ANNS.ChapterII.SheafModules.OpenDerived.proposition_3_67_modules`](../ANNS/ChapterII/OpenDerivedSequence.lean#L37) |
| [II.3.68](THEOREM_INDEX.md#ii-3-68) | Definition · Families of supports and submodules of sections with supports | 275 | — | [`ANNS.ChapterII.SheafModules.Supports`](../ANNS/ChapterII/SupportFamilies.lean#L24) |
| [II.3.69](THEOREM_INDEX.md#ii-3-69) | Left exactness and derived functors of sections with supports | 275 | — | [`ANNS.ChapterII.SheafModules.gamma`](../ANNS/ChapterII/SupportedSections.lean#L48) |
| [II.3.70](THEOREM_INDEX.md#ii-3-70) | Acyclic resolutions for cohomology with supports | 276 | — | [`ANNS.ChapterII.SheafModules.proposition_3_70_i`](../ANNS/ChapterII/AcyclicSupports.lean#L27) |
| [II.3.71](THEOREM_INDEX.md#ii-3-71) | Long exact sequence for local cohomology with support in a closed set | 277 | — | [`ANNS.ChapterII.SheafModules.Localization.proposition_3_71_modules`](../ANNS/ChapterII/LocalizationSequence.lean#L49) |
| [II.3.72](THEOREM_INDEX.md#ii-3-72) | Compact supports and the direct limit of cohomology over complements of compact sets | 277 | — | [`ANNS.ChapterII.SheafModules.Localization.proposition_3_72_modules`](../ANNS/ChapterII/LocalizationCompact.lean#L39) |
| [II.3.73](THEOREM_INDEX.md#ii-3-73) | Comparing resolutions by differential forms and currents with compact supports | 278 | — | [`ANNS.ChapterII.LocalDeRham.formula73`](../ANNS/ChapterII/LocalDRFormula73.lean#L32) |
| [II.3.74](THEOREM_INDEX.md#ii-3-74) | Mayer–Vietoris sequence with compact supports and the connecting map for fine sheaves | 279 | — | [`ANNS.ChapterII.SheafModules.CompactMV.Intrinsic.proposition_3_74_modules`](../ANNS/ChapterII/IntrinsicModuleSequence.lean#L70) |
| [II.3.75](THEOREM_INDEX.md#ii-3-75) | Ordered Čech complex and global sections | 283 | — | [`ANNS.ChapterII.OrderedCech.example_3_75`](../ANNS/ChapterII/CechGlobalSections.lean#L104) |
| [II.3.76](THEOREM_INDEX.md#ii-3-76) | Definition · Refinements of covers and independence of the refinement map | 283 | — | [`ANNS.ChapterII.OrderedCech.Refinement`](../ANNS/ChapterII/CechRefinement.lean#L28) |
| [II.3.77](THEOREM_INDEX.md#ii-3-77) | Definition · Čech cohomology as a direct limit over all covers | 284 | — | [`ANNS.ChapterII.OrderedCech.definition_3_77`](../ANNS/ChapterII/CechDirectLimit.lean#L48) |
| [II.3.78](THEOREM_INDEX.md#ii-3-78) | Definition · Leray covers and the case of injective sheaves | 284 | — | [`ANNS.ChapterII.OrderedCech.Leray`](../ANNS/ChapterII/CechLeray.lean#L39) |
| [II.3.79](THEOREM_INDEX.md#ii-3-79) | Čech comparison, Leray’s theorem and the comparison isomorphism on paracompact Hausdorff spaces | 285 | — | [`ANNS.ChapterII.OrderedCech.Comparison.theorem_3_79_i`](../ANNS/ChapterII/CechCanonicalComparison.lean#L47) |
| [II.3.80](THEOREM_INDEX.md#ii-3-80) | Agreement of the connecting maps in Čech and sheaf cohomology | 288 | — | [`ANNS.ChapterII.OrderedCech.Comparison.boundary_compare`](../ANNS/ChapterII/CechDerivedBoundary.lean#L46) |
| [II.3.81](THEOREM_INDEX.md#ii-3-81) | Locally constant sheaves, open star covers and singular cohomology | 290 | — | [`ANNS.ChapterII.OrderedCech.TopologicalComparison.proposition_3_81`](../ANNS/ChapterII/ConvexGoodComparison.lean#L60) |
| [II.3.82](THEOREM_INDEX.md#ii-3-82) | Comparison of de Rham, singular and Čech cohomology | 290 | — | [`ANNS.ChapterII.LocalDeRham.example_3_82_forms`](../ANNS/ChapterII/LocalDRCechScalar.lean#L54) |
| [II.3.83](THEOREM_INDEX.md#ii-3-83) | Sheaves of parallel sections of flat bundles and the de Rham comparison | 290 | — | [`ANNS.ChapterII.LocalDeRham.example_3_83_cech`](../ANNS/ChapterII/LocalDRGlobalCech.lean#L43) |
| [II.3.84](THEOREM_INDEX.md#ii-3-84) | Local primitives, signs of degree-one Čech classes and periods | 290 | — | [`ANNS.ChapterII.Primitive.example_3_84_singular`](../ANNS/ChapterII/PrimitiveOrdinary.lean#L61) |
| [II.3.85](THEOREM_INDEX.md#ii-3-85) | Isomorphism classes of G-flat bundles, first Čech cohomology and inverse monodromy | 291 | — | [`ANNS.ChapterII.Transition.FlatClass.remark_3_85`](../ANNS/ChapterII/TransitionClass.lean#L74) |
| [II.3.86](THEOREM_INDEX.md#ii-3-86) | Continuous exponential sequence, first Chern class and classification of complex line bundles | 292 | — | [`ANNS.ChapterII.ContinuousAtlas.example_3_86_lines`](../ANNS/ChapterII/ContinuousAtlasClassification.lean#L79) |
| [II.3.87](THEOREM_INDEX.md#ii-3-87) | Smooth exponential sequence and agreement with the topological first Chern class | 293 | — | [`ANNS.ChapterII.SmoothExponentialSequence.example_3_87`](../ANNS/ChapterII/SmoothChernClass.lean#L66) |
| [II.3.88](THEOREM_INDEX.md#ii-3-88) | Injectivity from integral to complex coefficients and topological triviality of flat complex line bundles | 294 | 878 | [`ANNS.ChapterII.ContinuousAtlas.mini_exercise_3_88_i_lc`](../ANNS/ChapterII/FlatChernLocally.lean#L44) |
| [II.3.89](THEOREM_INDEX.md#ii-3-89) | Definition · Ringed spaces and locally ringed spaces | 294 | — | [`ANNS.ChapterII.Ringed.definition_3_89`](../ANNS/ChapterII/RingedBasics.lean#L28) |
| [II.3.90](THEOREM_INDEX.md#ii-3-90) | Definition · Structure sheaf notation and examples with continuous and holomorphic functions | 294 | — | [`ANNS.ChapterII.Ringed.structureSheaf`](../ANNS/ChapterII/RingedBasics.lean#L35) |
| [II.3.91](THEOREM_INDEX.md#ii-3-91) | Maximal ideals and residue fields of stalks and local homomorphisms | 295 | — | [`ANNS.ChapterII.Ringed.remark_3_91`](../ANNS/ChapterII/RingedBasics.lean#L37) |
| [II.3.92](THEOREM_INDEX.md#ii-3-92) | Definition · Morphisms of ringed spaces and locality | 295 | — | [`ANNS.ChapterII.Ringed.definition_3_92`](../ANNS/ChapterII/RingedBasics.lean#L53) |
| [II.3.93](THEOREM_INDEX.md#ii-3-93) | Morphisms of structure sheaves via adjunction | 296 | — | [`ANNS.ChapterII.Ringed.adjointSharp`](../ANNS/ChapterII/RingedBasics.lean#L69) |
| [II.3.94](THEOREM_INDEX.md#ii-3-94) | Category of complex locally ringed spaces and composition of morphisms | 297 | 879 | [`ANNS.ChapterII.Ringed.LocRingSpC.mini_exercise_3_94`](../ANNS/ChapterII/RingedCategory.lean#L81) |
| [II.3.95](THEOREM_INDEX.md#ii-3-95) | Values of sections in residue fields and compatibility with morphisms | 297 | — | [`ANNS.ChapterII.Ringed.LocRingSpC.remark_3_95`](../ANNS/ChapterII/RingedValues.lean#L66) |
| [II.3.96](THEOREM_INDEX.md#ii-3-96) | The one-point space over the complex numbers as a terminal object | 298 | — | [`ANNS.ChapterII.Ringed.LocRingSpC.remark_3_96`](../ANNS/ChapterII/RingedPoint.lean#L75) |
| [II.3.97](THEOREM_INDEX.md#ii-3-97) | Recovering smooth manifolds as locally ringed spaces | 298 | — | [`ANNS.ChapterII.Ringed.LocRingSpC.example_3_97_characterization`](../ANNS/ChapterII/RingedReconstructManifold.lean#L73) |
| [II.3.98](THEOREM_INDEX.md#ii-3-98) | Inverse image and pullback to a point | 302 | — | [`ANNS.ChapterII.Ringed.Origin.example_3_98_inverse`](../ANNS/ChapterII/RingedOrigin.lean#L80) |
| [II.3.99](THEOREM_INDEX.md#ii-3-99) | Exactness of inverse image and the pullback–direct image adjunction for modules | 303 | — | [`ANNS.ChapterII.Ringed.Modules.proposition_3_99_i`](../ANNS/ChapterII/RingedAdjunction.lean#L43) |
| [II.3.100](THEOREM_INDEX.md#ii-3-100) | Definition · Higher direct images and cohomology on inverse images of open sets | 304 | — | [`ANNS.ChapterII.Ringed.Modules.definition_3_100`](../ANNS/ChapterII/HigherDirectImage.lean#L39) |
| [II.3.101](THEOREM_INDEX.md#ii-3-101) | Leray five-term exact sequence and naturality of its four maps | 304 | — | [`ANNS.ChapterII.Ringed.Modules.proposition_3_101`](../ANNS/ChapterII/HigherDirectFiveTerms.lean#L47) |
| [II.3.102](THEOREM_INDEX.md#ii-3-102) | Computing the five-term exact sequence via acyclic resolutions | 308 | — | [`ANNS.ChapterII.Ringed.Modules.remark_3_102_resolution`](../ANNS/ChapterII/DirectFineResolution.lean#L56) |
| [II.3.103](THEOREM_INDEX.md#ii-3-103) | Definition · Locally free modules, rank and invertible modules | 308 | — | [`ANNS.ChapterII.Ringed.Modules.definition_3_103`](../ANNS/ChapterII/RingedFree.lean#L43) |
| [II.3.104](THEOREM_INDEX.md#ii-3-104) | Sheaf of units and gluing of invertible modules | 310 | — | [`ANNS.ChapterII.Ringed.Descent.remark_3_104`](../ANNS/ChapterII/RingedPic.lean#L84) |
| [II.3.105](THEOREM_INDEX.md#ii-3-105) | Definition · Sheafification of tensor products and flat modules | 312 | — | [`ANNS.ChapterII.Ringed.Modules.definition_3_105`](../ANNS/ChapterII/RingedTensor.lean#L44) |
| [II.3.106](THEOREM_INDEX.md#ii-3-106) | Definition · Terminology of flat modules and flat bundles | 312 | — | [`ANNS.ChapterII.Ringed.Modules.Flat`](../ANNS/ChapterII/RingedTensor.lean#L42) |
| [II.3.107](THEOREM_INDEX.md#ii-3-107) | Exactness of pullback under flatness | 312 | — | [`ANNS.ChapterII.Ringed.Modules.proposition_3_107_flat`](../ANNS/ChapterII/RingedComparison.lean#L72) |
| [II.3.108](THEOREM_INDEX.md#ii-3-108) | Splitting quotient maps of continuous and smooth complex vector bundles | 312 | — | [`ANNS.ChapterII.Ringed.BundleSections.proposition_3_108_i`](../ANNS/ChapterII/BundleSheafQuotient.lean#L40) |
| [II.3.109](THEOREM_INDEX.md#ii-3-109) | Plane domains, schemes and non-Noetherian rings of global sections | 314 | — | [`ANNS.ChapterII.Ringed.Origin.remark_3_109`](../ANNS/ChapterII/SchemeDomain.lean#L50) |
| [II.3.110](THEOREM_INDEX.md#ii-3-110) | Inverse image and fiber at a point, residue map on holomorphic germs | 314 | — | [`ANNS.ChapterII.Ringed.Origin.remark_3_110`](../ANNS/ChapterII/SchemeDomain.lean#L89) |
| [II.3.111](THEOREM_INDEX.md#ii-3-111) | Definition · Cofinality of finite Leray refinements along a compact set | 315 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.definition_3_111`](../ANNS/ChapterII/CompactLerayNeighborhoods.lean#L43) |
| [II.3.112](THEOREM_INDEX.md#ii-3-112) | Direct limit of cohomology over neighborhoods of a compact set | 315 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.theorem_3_112`](../ANNS/ChapterII/CompactNeighborhood.lean#L63) |
| [II.3.113](THEOREM_INDEX.md#ii-3-113) | Neighborhood comparison without finite Leray covers and separation along a subset | 315 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.remark_3_113`](../ANNS/ChapterII/CompactNeighborhood.lean#L77) |
| [II.3.114](THEOREM_INDEX.md#ii-3-114) | Simultaneous shrinking of a finite cover near a compact set | 316 | — | [`ANNS.ChapterII.lemma_3_114`](../ANNS/ChapterII/FiniteTupleShrinking.lean#L21) |
| [II.3.115](THEOREM_INDEX.md#ii-3-115) | Extending finite Čech data to a neighborhood and vanishing after shrinking | 318 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Trace.lemma_3_115_i`](../ANNS/ChapterII/CompactTraceLift.lean#L48) |
| [II.3.116](THEOREM_INDEX.md#ii-3-116) | Refinements controlling all multiple intersections of a finite cover | 321 | — | [`ANNS.ChapterII.OrderedCech.Comparison.lemma_3_116`](../ANNS/ChapterII/CompactTupleRefinement.lean#L35) |
| [II.3.117](THEOREM_INDEX.md#ii-3-117) | Extending flat line bundles to neighborhoods and uniqueness after shrinking | 323 | — | [`ANNS.ChapterII.Transition.FlatClass.Extension.example_3_117`](../ANNS/ChapterII/FlatExtensionLines.lean#L45) |
| [II.3.118](THEOREM_INDEX.md#ii-3-118) | Countable cofinal sequences of Leray covers with compact closures | 324 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Along.remark_3_118_local`](../ANNS/ChapterII/CompactFrechetLocal.lean#L172) |
| [II.3.119](THEOREM_INDEX.md#ii-3-119) | Inverse limits, sheaf cohomology and the Mittag–Leffler condition | 325 | — | [`ANNS.ChapterII.OrderedCech.Comparison.Towers.remark_3_119`](../ANNS/ChapterII/ProjectiveCechTransfer.lean#L68) |

## Exercises

| ANNS | Topic | Page | Appendix | Example declaration |
| --- | --- | ---: | ---: | --- |
| [II.Ex.1](THEOREM_INDEX.md#ii-ex-1) | The ∂̄ equation on the plane and the Dolbeault exact sequence | 328 | 880 | [`ANNS.ChapterII.CauchyOperator.exercise_II_1_i`](../ANNS/ChapterII/CauchyOperator.lean#L57) |
| [II.Ex.2](THEOREM_INDEX.md#ii-ex-2) | Holomorphic exponential sequence on an annulus and the negative winding number in the connecting map | 328 | 883 | [`ANNS.ChapterII.AnnularExponential.exercise_II_2_i_derived`](../ANNS/ChapterII/AnnulusBoundaryExercise.lean#L43) |
| [II.Ex.3](THEOREM_INDEX.md#ii-ex-3) | Čech refinements, injectivity, a counterexample to surjectivity and Leray covers | 329 | 886 | [`ANNS.ChapterII.OrderedCech.exercise_II_3_i`](../ANNS/ChapterII/CechRefinementInjective.lean#L66) |
