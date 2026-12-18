module

public import Oka.CutStein
public import Oka.CoverOpenStein

/-! Reciprocals keep the values of a holomorphic function on a compact hull away from every omitted value. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}

theorem reciprocal (a : A.Calculus) (s : A.Global) (z : ℂ) (h : ∀ x, A.val s x ≠ z) :
    ∃ b : A.Global, ∀ x, A.val b x = (A.val s x - z)⁻¹ := by
  let π : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  apply a (fun _ : Unit => s) ⊤ (fun t => (π t - z)⁻¹) _ |>.imp
  · exact fun _ e x => e ⟨x,trivial⟩
  · intro x _
    exact ((π.analyticAt _).sub analyticAt_const).inv (sub_ne_zero.mpr (h x))

theorem gap (a : A.Calculus) (s : A.Global) (z : ℂ) (h : ∀ x, A.val s x ≠ z)
    (t : IsCompact K) :
    ∃ r : ℝ, ∀ x ∈ A.hull K, 1 ≤ r * ‖A.val s x - z‖ := by
  obtain ⟨b,e⟩ := reciprocal a s z h
  obtain ⟨r,bh⟩ := t.bddAbove_image (A.continuous b).norm.continuousOn
  refine ⟨r,fun x hx => ?_⟩
  have u := hx b r (fun y hy => bh (mem_image_of_mem _ hy))
  rw [e,norm_inv] at u
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (h x)))).mp u
end Oka.Grauert.DimensionVanishing
