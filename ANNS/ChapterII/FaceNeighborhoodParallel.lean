module

public import ANNS.ChapterII.GoodParallelLeray
public import ANNS.ChapterII.FaceNeighborhoodUses

/-! # ANNS II.3.118. Apply finite Leray refinements to actual sheaves of parallel sections of flat bundles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open scoped ContDiff Manifold
open SimplicialStars OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    [T2Space M] [SigmaCompactSpace M] {ι : Type} (T : Triangulation M ι) {Z : Set M}


theorem parallel_rigid : Rigid (Parallel.sheaf c hc A) :=
  fun V _ ↦ Parallel.flat_rigid c hc A V

include T in
theorem parallel_leray (hZ : IsCompact Z) :
    Along.definition_3_111 Z (Parallel.sheaf c hc A) :=
  finite_leray T hZ (parallel_rigid c hc A)

include T in
theorem parallel_stage (D : Tower Z) (n : ℕ) :
    Along.OnUnion (Parallel.sheaf c hc A) (D.P n).U :=
  (D.P n).on_union T (parallel_rigid c hc A)

open FrechetCech FrechetCech.Sequence

theorem parallel_comparison [SectionSpaces (Parallel.sheaf c hc A)]
    (D : Tower Z) (hZ : IsCompact Z) (q : ℕ) :
    Function.Bijective (toCenter (D.stages T (parallel_rigid c hc A))
      (D.smaller T (parallel_rigid c hc A)) q) :=
  D.comparison T _ hZ q

end ANNS.ChapterII.FaceNeighborhood
