module

public import ANNS.ChapterII.TopologicalComparisonFlatCohomology
public import ANNS.ChapterII.GoodOpenFrameTrace
public import ANNS.ChapterII.ConvexGoodCharts
public import ANNS.ChapterI.NativeRestrictionContractible

/-! # II.3.83. The sheaf of flat sections is acyclic on adapted good intersections -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 250000

open CategoryTheory TopologicalSpace Opposite
open scoped ContDiff Manifold

namespace ANNS.ChapterII.OrderedCech.Parallel
open BundleConnection.Primal NativeCechForms NativeCechFlat

variable {E J B : Type} {M : TopCat.{0}} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [Group B] [TopologicalSpace B] {r : ℕ}
    [DistribMulAction B (Fin r → ℂ)] [SMulCommClass B ℂ (Fin r → ℂ)]
    [ContinuousSMul B (Fin r → ℂ)] (c : CousinData.Cocycle J M B) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    {ι : Type} (U : ι → Opens M)

open Comparison


open TopologicalComparison
variable [T2Space M] [SigmaCompactSpace M]

theorem flat_rigid (V : Opens M) [ContractibleSpace V] : RigidOn (sheaf c hc A) V := by
  intro W i hW
  let a := NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square c hc A V)
  let b := NonnegativeCohomology.zeroEquiv _ (NativeOpenFlat.d_square c hc A W)
  have h := NativeOpenFlat.cohomologyRestriction_contractible c hc A W V i 0
  exact b.bijective.comp (h.comp a.symm.bijective)

theorem parallel_leray (j : ι → A.Index)
    (hj : ∀ i, (U i : Set M) ⊆ (A.chart (j i)).source)
    (hU : ∀ q (t : Fin (q+1) → ι), (intersection U t : Set M).Nonempty →
      ContractibleSpace (intersection U t)) (hu : iSup U = ⊤) :
    Leray (sheaf c hc A) U := by
  refine ⟨hu,?_⟩
  intro q t ht n hn
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    have h : ContractibleSpace (meet U t) := hU q t ht
    obtain ⟨h₂,hp,hr⟩ := goodRefinements_of_chart_subset (A.chart (j (t 0))) (meet U t)
      (fun _ hx ↦ hj (t 0) (hx 0))
    exact rigid_open_positive _ _ (flat_rigid c hc A _) hr n

end ANNS.ChapterII.OrderedCech.Parallel
