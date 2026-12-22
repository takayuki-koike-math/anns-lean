module

public import ANNS.ChapterIII.RegularProductWeights

/-! # ANNS III.2.96. Changing a partition under absolute convergence of the mixed terms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second Oka.FiniteMap
variable {n m p k : ℕ} {A B U V Z : Set (H n)} {x z : H n}
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
open Positivity Bidegree Bidegree.Frame
open scoped Matrix
variable {W : Set (H n →L[ℂ] H p)} {L : H n →L[ℂ] H p} {M : H p →L[ℂ] H n}
open Slicing MeasureTheory
open scoped ENNReal
variable {X Y : Type} {S : Set X} {T : Set Y} {π : X → Y} {w : X → ℂ} {c : ℂ}
open ComplexGeometry.AnalyticGeometry.Integration
open Atlas.Paired
variable {r : ℝ} {g : X → H n}
variable {ι : Type} {v : X → ℝ} {d : ℝ}
variable [TopologicalSpace X] {e : OpenPartialHomeomorph X (Model p)}
    {G : H p → H n} {D : Set X}
open OrientedAtlasIntegral
variable {e : ι → OpenPartialHomeomorph X (Model p)} {u : ι → X → ℝ}
  {P Q : ι → Model p → ℝ} {b : ι → Model p → ℂ} {M : ℝ}
variable {κ : Type} {c : κ → OpenPartialHomeomorph X (Model p)}
open scoped Manifold

namespace Division

variable (P Q : Division c) (f : κ → Model p → ℂ)

def entry (i : P.Index) : ℂ :=
  chartIntegral (c (P.point i)) volume (f (P.point i)) (P.weight i)

def mixed (i : P.Index) (j : Q.Index) : ℂ :=
  chartIntegral (c (P.point i)) volume (f (P.point i)) (P.pair Q (i,j))

variable [ChartedSpace (Model p) X]

theorem change (O : OrientedCover c) (hf : Compatible c f) (i : P.Index) (j : Q.Index) :
    P.mixed Q f i j = Q.mixed P f j i := by
  unfold mixed
  have hs : Function.support (P.pair Q (i,j)) ⊆
      (c (P.point i)).source ∩ (c (Q.point j)).source := by
    intro x hx
    obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp (show P.weight i x * Q.weight j x ≠ 0 from hx)
    exact ⟨P.weights.inside _ (subset_tsupport _ hi),Q.weights.inside _ (subset_tsupport _ hj)⟩
  rw [chartIntegral_change _ _ volume _ _ _ hs
    ((SmoothChartLocalLp.transition_smooth _ _ (O.smooth _) (O.smooth _)).differentiableOn
      (by simp)) (O.positive _ _) (hf _ _)]
  congr 1
  funext x
  exact mul_comm _ _

theorem independent (O : OrientedCover c) (hf : Compatible c f)
    (hi : ∀ i, LocallyIntegrableOn (f i) (c i).target volume)
    (hs : Summable (Function.uncurry (P.mixed Q f))) :
    (∑' i, P.entry f i) = ∑' j, Q.entry f j := by
  calc
    _ = ∑' i, ∑' j, P.mixed Q f i j := tsum_congr fun i => P.split Q i _ (hi _)
    _ = ∑' j, ∑' i, P.mixed Q f i j := hs.tsum_comm.symm
    _ = ∑' j, ∑' i, Q.mixed P f j i := tsum_congr fun j =>
      tsum_congr fun i => P.change Q f O hf i j
    _ = _ := tsum_congr fun j => (Q.split P j _ (hi _)).symm

end Division

end ANNS.ChapterIII.RegularIntegration

