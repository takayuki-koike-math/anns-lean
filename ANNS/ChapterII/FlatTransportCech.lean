module

public import ANNS.ChapterII.FlatTransportParallel

/-! # ANNS II.3.65, II.3.73, II.3.83. Transport the comparison on all covers and on their colimit. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham.Change

open FunctionRegularity SheafModules BundleConnection.Primal FlatMaps
open Filter Topology
open scoped ContDiff Manifold
variable {J L B : Type} {M : TopCat.{0}} [Group B] [TopologicalSpace B]
    {c : CousinData.Cocycle J M B} {d : CousinData.Cocycle L M B}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (P : Along c d id) (hc : c.IsFlat) (hd : d.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (d.NativeFiber (F := Fin r → ℂ) hd))
variable [T2Space M] [SigmaCompactSpace M]

open OrderedCech
attribute [local instance] OrderedCech.has_ext

theorem ext_comparison (q : ℕ) (z : Comparison.Hs (Parallel.sheaf c hc A) q) :
    ordinaryH P hc hd A D q (example_3_83 c hc A q z) =
      example_3_83 d hd D q (Sheaf.H.map (parallel P hc hd A D).hom q z) := by
  obtain ⟨x,rfl⟩ := (parallelCohomology c hc A q).surjective z
  rw [example_3_83_sections,ordinary,parallel_cohomology,example_3_83_sections]

theorem global_cech (q : ℕ) (z : Comparison.Global (Parallel.sheaf c hc A) q) :
    ordinaryH P hc hd A D q (example_3_83_cech c hc A q z) =
      example_3_83_cech d hd D q (Comparison.globalCoeff (parallel P hc hd A D).hom q z) := by
  rw [example_3_83_compare,example_3_83_compare,ext_comparison,Comparison.global_natural]

theorem cover_cech {ι : Type} {U : ι → Opens M} (h : iSup U = ⊤) (q : ℕ)
    (z : Comparison.Hc (Parallel.sheaf c hc A) U q) :
    ordinaryH P hc hd A D q
      (example_3_83 c hc A q (Comparison.kappa (Parallel.sheaf c hc A) q h z)) =
    example_3_83 d hd D q (Comparison.kappa (Parallel.sheaf d hd D) q h
      (Comparison.hm U (parallel P hc hd A D).hom q z)) := by
  rw [ext_comparison,Comparison.kappa_natural]

end ANNS.ChapterII.LocalDeRham.Change
