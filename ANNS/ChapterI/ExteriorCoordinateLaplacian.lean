module

public import ANNS.ChapterI.ExteriorCoordinateOperators
public import ANNS.ChapterI.ExteriorCartanFormula

/-! # The actual coordinate Laplacian on all form degrees

For a finite family of constant directions, d delta + delta d is the negative
sum of the second directional derivatives, including form degree zero.
Here delta is the concrete contraction/derivative operator. Identification with
the general Hodge-star-defined codifferential remains a separate theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
open ContinuousAlternatingMap
open scoped ContDiff Classical

namespace ANNS.ExteriorSymbol

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem extDeriv_neg_sum {p : ℕ} (a : ι → E → E [⋀^Fin p]→L[ℝ] F) {x : E}
    (ha : ∀ i,DifferentiableAt ℝ (a i) x) :
    extDeriv (fun y ↦ -∑ i,a i y) x= -∑ i,extDeriv (a i) x := by
  simp only [extDeriv,fderiv_fun_neg,fderiv_fun_sum (fun i _ ↦ ha i)]
  change (alternatizeUncurryFinCLM ℝ E F) (-∑ i,fderiv ℝ (a i) x)=_
  rw [map_neg,_root_.map_sum]
  rfl

omit [Fintype ι] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem directional_contDiff {p : ℕ} {a : E → E [⋀^Fin p]→L[ℝ] F}
    (ha : ContDiff ℝ ∞ a) (v : E) : ContDiff ℝ ∞ (fun y ↦ fderiv ℝ a y v) :=
  (ha.fderiv_right (by simp)).clm_apply contDiff_const

theorem coordinateCodifferential_contDiff (v : ι → E) (p : ℕ)
    {a : E → E [⋀^Fin (p+1)]→L[ℝ] F} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (coordinateCodifferential v p a) := by
  apply ContDiff.neg
  apply ContDiff.sum
  intro i _
  exact ((contractionCLM (F := F) (v i) p).restrictScalars ℝ).contDiff.comp
    (directional_contDiff ha (v i))

def coordinateLaplace (v : ι → E) : (p : ℕ) →
    (E → E [⋀^Fin p]→L[ℝ] F) → E → E [⋀^Fin p]→L[ℝ] F
  | 0,a,x => coordinateCodifferential v 0 (extDeriv a) x
  | p+1,a,x => coordinateCodifferential v (p+1) (extDeriv a) x+
      extDeriv (coordinateCodifferential v p a) x

theorem coordinateLaplace_eq_second_derivatives (v : ι → E) (p : ℕ)
    {a : E → E [⋀^Fin p]→L[ℝ] F} (ha : ContDiff ℝ ∞ a) (x : E) :
    coordinateLaplace v p a x= -∑ i,fderiv ℝ (fun y ↦ fderiv ℝ a y (v i)) x (v i) := by
  have ha₂ : ContDiffAt ℝ 2 a x := ha.contDiffAt.of_le (by simp)
  cases p with
  | zero =>
    change -(∑ i,contractionCLM (v i) 0 (fderiv ℝ (extDeriv a) x (v i)))= _
    simp_rw [← extDeriv_directional _ ha₂,cartan_constant_zero]
  | succ p =>
    have hd (i : ι) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ a y (v i)) x :=
      (directional_contDiff ha (v i)).differentiable (by simp) x
    have hc (i : ι) : DifferentiableAt ℝ
        (fun y ↦ contractionCLM (v i) p (fderiv ℝ a y (v i))) x :=
      ((contractionCLM (F := F) (v i) p).restrictScalars ℝ).differentiableAt.comp x (hd i)
    change -(∑ i,contractionCLM (v i) (p+1) (fderiv ℝ (extDeriv a) x (v i)))+
      extDeriv (fun y ↦ -∑ i,contractionCLM (v i) p (fderiv ℝ a y (v i))) x= _
    rw [extDeriv_neg_sum _ hc,← neg_add,← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← extDeriv_directional _ ha₂]
    exact cartan_constant (v i) p (hd i)

end ANNS.ExteriorSymbol
