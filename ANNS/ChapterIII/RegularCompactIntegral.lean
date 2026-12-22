module

public import ANNS.ChapterIII.RegularPartitionChange

/-! # ANNS III.2.96. Agreement with the Chapter I integral for compact pullback support. -/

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

variable [ChartedSpace (Model p) X] [IsManifold 𝓘(ℝ,Model p) ∞ X]
    [T2Space X] [SigmaCompactSpace X] (P : Division c) (O : OrientedCover c)
    (K : Compacts X) (f : κ → Model p → ℂ)

/-- On compactly supported coefficients the countable sum agrees with
the finite-partition definition in Chapter I. -/
theorem compact_value (hi : ∀ i, LocallyIntegrableOn (f i) (c i).target volume)
    (hs : Supported c K f) (hf : Compatible c f) :
    (∑' i, P.entry f i) = OrientedAtlasIntegral.integral c volume O K f := by
  obtain ⟨s,h0,h1⟩ := P.active K.isCompact
  have he (i) (hi : i ∉ s) : P.entry f i = 0 := by
    unfold entry chartIntegral
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (c (P.point i)).open_target.measurableSet] with y hy
    by_cases hz : (c (P.point i)).symm y ∈ K
    · rw [h0 i hi _ hz,zero_smul]
      rfl
    rw [hs _ _ hy hz,smul_zero]
    rfl
  rw [tsum_eq_sum he, ← Finset.sum_attach]
  let Q := compactPartition c O K
  have hsum (x : X) (hx : x ∈ K) : ∑ i : s, P.weight i.val x = 1 :=
    (Finset.sum_attach s (fun i => P.weight i x)).trans (h1 _ hx)
  apply finiteIntegral_independent_of_locallyIntegrable volume
    (fun i : s => c (P.point i.val)) (fun j => c (Q.chart j))
    (fun i => f (P.point i.val)) (fun j => f (Q.chart j)) K
    (fun i => P.weight i.val) (fun j => Q.weight j)
    (fun i => P.weights.continuous i.val) (fun j => (Q.weight j).property.continuous)
    (fun i => P.weights.compact i.val) Q.compact (fun i => P.weights.inside i.val)
    Q.subordinate hsum Q.sum_eq_one
    (fun i => hs (P.point i.val)) (fun j => hs (Q.chart j))
    (fun i => hi (P.point i.val)) (fun j => hi (Q.chart j))
  · exact fun i j =>
      (SmoothChartLocalLp.transition_smooth _ _ (O.smooth _) (O.smooth _)).differentiableOn
        (by simp)
  · exact fun i j => O.positive (P.point i.val) (Q.chart j)
  · exact fun i j => hf (P.point i.val) (Q.chart j)

end Division

end ANNS.ChapterIII.RegularIntegration
