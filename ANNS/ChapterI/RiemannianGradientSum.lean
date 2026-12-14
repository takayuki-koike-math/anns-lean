module

public import ANNS.ChapterI.RiemannianGradient

/-! # Differentiate finite sums of real-valued weights
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.RiemannianCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace (Fin n → ℝ) M]
local notation "I" => 𝓘(ℝ,Fin n → ℝ)
local notation "E" => (Fin n → ℝ)
local notation "F" => TangentSpace I

variable {ι : Type*} (s : Finset ι) (w : ι → M → ℝ) {x : M}

theorem grad_sum (hw : ∀ i,ContMDiffAt I 𝓘(ℝ) ∞ (w i) x) :
    grad (n := n) (∑ i ∈ s,w i) x = ∑ i ∈ s,grad (n := n) (w i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact grad_const 0
  | @insert i s hi ih =>
    have h : ContMDiffAt I 𝓘(ℝ) ∞ (∑ j ∈ s,w j) x := by
      rw [show (∑ j ∈ s,w j) = fun z ↦ ∑ j ∈ s,w j z by ext; simp]
      exact ContMDiffAt.sum (fun j _ ↦ hw j)
    rw [Finset.sum_insert hi,Finset.sum_insert hi,grad_add (hw i) h,ih]

theorem compact_sum (hw : ∀ i,HasCompactSupport (w i)) :
    HasCompactSupport (∑ i ∈ s,w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasCompactSupport,tsupport]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hw i).add ih

end ANNS.RiemannianCutoff
