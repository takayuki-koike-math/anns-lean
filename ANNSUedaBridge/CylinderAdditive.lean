module

public import ANNSUedaBridge.CylinderAlgebra

/-! # ANNS III.3.12. Termwise differentiation in Wirtinger coordinates. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


open scoped ComplexConjugate

theorem jac_sum {a b : ι → ℂ} {u v : ℂ}
    (ha : HasSum a u) (hb : HasSum b v) :
    HasSum (fun i => jac (a i) (b i)) (jac u v) := by
  exact (ha.smul_const (ContinuousLinearMap.id ℝ ℂ)).add
    (hb.smul_const (Complex.conjCLE : ℂ →L[ℝ] ℂ))

theorem sum_bound {u : ι → ℝ} {F : ι → ℂ} (hu : Summable u)
    (h : ∀ i, ‖F i‖ ≤ C * u i) :
    Summable F ∧ ‖∑' i, F i‖ ≤ C * ∑' i, u i := by
  have h₀ : Summable (fun i => ‖F i‖) :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) h (hu.mul_left C)
  exact ⟨h₀.of_norm,(norm_tsum_le_tsum_norm h₀).trans
    ((h₀.tsum_le_tsum h (hu.mul_left C)).trans_eq (tsum_mul_left ..))⟩

theorem jac_deriv_sum {u : ι → ℝ} {R : ι → ℂ → ℂ}
    (hu : Summable u) (hP : ∀ i z, ‖P i z‖ ≤ u i)
    (hQ : ∀ i z, ‖Q i z‖ ≤ 3 * u i) (hR : ∀ i z, ‖R i z‖ ≤ 4 * u i)
    (hd : ∀ i z, HasFDerivAt (R i) (jac (Q i z) (P i z)) z) (z : ℂ) :
    HasFDerivAt (fun w => ∑' i, R i w) (jac (∑' i, Q i z) (∑' i, P i z)) z := by
  have hv : ∀ i x, ‖jac (Q i x) (P i x)‖ ≤ 4 * u i := by
    intro i x
    refine (jac_le _ _).trans ?_
    linarith only [hQ i x,hP i x]
  have ha := hasFDerivAt_tsum (hu.mul_left 4) hd hv
    (x₀ := (0 : ℂ)) (Summable.of_norm_bounded (hu.mul_left 4) (fun i => hR i 0)) z
  have h₁ : Summable (fun i => Q i z) :=
    .of_norm_bounded (hu.mul_left 3) (fun i => hQ i z)
  have h₂ : Summable (fun i => P i z) := .of_norm_bounded hu (fun i => hP i z)
  rwa [(jac_sum h₁.hasSum h₂.hasSum).tsum_eq] at ha

end Renormalization
end
end ANNS.ChapterIII.Dynamics
