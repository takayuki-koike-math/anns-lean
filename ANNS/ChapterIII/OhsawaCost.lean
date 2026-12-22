module

public import ANNS.ChapterIII.CompleteKahlerWeight

/-! # ANNS III.2.195. Nakano estimates for semipositive curvature with a lower bound only where the data are nonzero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H r) V)] {P : Presentation A V r}
variable {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {c : ℝ} {κ : X → ℝ} {K : Set X}

def ChargeBound (p q : ℕ) (κ : X → ℝ) : Prop :=
  ∀ (a : Tests P p q) (x : X), κ x * ‖atFibre g h p q x a‖ ^ 2 ≤ charge g h a x

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem of_bounds (hb : Bounds g h p q κ) : ChargeBound g h p q κ := by
  intro a x
  rw [atFibre_norm_sq]
  exact bounds_apply g h hb (test_degree a) x

theorem cost (u : L2Forms g h p q) (hc : 0 < c)
    (hn : ∀ x, 0 ≤ κ x) (hb : ChargeBound g h p q κ)
    (hp : ∀ᵐ x ∂dV g, sectionOf g h u x ≠ 0 → c ≤ κ x) :
    Cost g h u (Hodge.weight g h (fun _ => c) u) := by
  have hz (a : Tests P p q) (x : X) : 0 ≤ charge g h a x :=
    (mul_nonneg (hn x) (sq_nonneg _)).trans (hb a x)
  refine ⟨fun _ => div_nonneg (sq_nonneg _) hc.le,
    (Represents.square g h (sectionOf_rep g h u)).1.div_const c,hz,fun a => ?_⟩
  filter_upwards [hp] with x hx
  by_cases e : sectionOf g h u x = 0
  · simp [Hodge.weight,e]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans ?_
  rw [mul_pow,Hodge.weight,div_mul_eq_mul_div,le_div_iff₀ hc,mul_assoc,mul_comm _ c]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (hx e) (sq_nonneg _)).trans (hb a x)) (sq_nonneg _)

theorem cost_total (u : L2Forms g h p q) (c : ℝ) :
    (∫ x, Hodge.weight g h (fun _ => c) u x ∂dV g) = c⁻¹ * ‖u‖ ^ 2 := by
  simp only [Hodge.weight,integral_const_mul, (Represents.square g h (sectionOf_rep g h u)).2,div_eq_inv_mul]

variable (hcpl : g.Complete) (hg : g.Kahler)
include hcpl hg

theorem solve (u : L2Forms g h p (q+1)) (hu : u ∈ (dolbeault g h p (q+1)).ker)
    (hc : 0 < c) (hn : ∀ x, 0 ≤ κ x) (hb : ChargeBound g h p (q+1) κ)
    (hp : ∀ᵐ x ∂dV g, sectionOf g h u x ≠ 0 → c ≤ κ x) :
    ∃ f, (f,u) ∈ (dolbeault g h p q).graph ∧ ‖f‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 := by
  rw [← cost_total g h u c]
  exact weighted_of_core g h hg (core_of_complete g h hcpl p q) hu (cost g h u hc hn hb hp)

theorem estimate_230 (u : L2Forms g h p (q+1))
    (hc : 0 < c) (hn : ∀ x, 0 ≤ κ x) (hb : ChargeBound g h p (q+1) κ)
    (hp : ∀ᵐ x ∂dV g, sectionOf g h u x ≠ 0 → c ≤ κ x)
    (v : (dolbeault g h p q).adjoint.domain) (hv : v.val ∈ (dolbeault g h p (q+1)).ker) :
    ‖⟪v.val,u⟫_ℂ‖ ^ 2 ≤ c⁻¹ * ‖u‖ ^ 2 * ‖(dolbeault g h p q).adjoint v‖ ^ 2 := by
  rw [← cost_total g h u c,norm_inner_symm]
  exact ingredient_181 g h hg (core_of_complete g h hcpl p q) (cost g h u hc hn hb hp) v hv

end ANNS.ChapterIII.Ohsawa


