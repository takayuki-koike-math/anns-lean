module

public import ANNS.ChapterI.EllipticExpressionDerivatives

/-! # Composing with the regularizing differential operator preserves ellipticity
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

variable {U : Set (Chart n)}
    {T T' : (Chart n → ℂ) → Chart n → ℂ} {S S' : Chart n → Chart n → ℂ}


def besselTop (ξ : Chart n) : ℂ := (angularUnit^2)⁻¹ * ∑ i : Fin n,(ξ i:ℂ)^2

theorem besselTop_ne {ξ : Chart n} (hξ : ξ ≠ 0) : besselTop ξ ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hξ
  have h : 0 < ∑ i, ξ i ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ angularUnit_ne))
    (by exact_mod_cast h.ne')

theorem Expression.bessel (h : Expression U m T S) (hU : IsOpen U) (k : ℕ) :
    Expression U (m+2*k) (fun f ↦ besselPower k (T f))
      (fun x ξ ↦ besselTop ξ ^ k * S x ξ) := by
  induction k with
  | zero => simpa [besselPower] using h
  | succ k ih =>
    have h0 := ih.raise hU (Nat.lt_add_of_pos_right (by decide : 0 < 2))
    have h1 := (Expression.sum Finset.univ fun i : Fin n ↦
      (ih.derivative hU i).derivative hU i).mul (a := fun _ ↦ (angularUnit^2)⁻¹)
        contDiffOn_const
    rw [Nat.mul_succ,← Nat.add_assoc]
    apply (h0.add h1).congr (fun _ _ _ _ ↦ rfl)
    intro x _ ξ
    rw [zero_add,pow_succ' _ k,mul_assoc]
    unfold besselTop
    rw [mul_assoc (angularUnit^2)⁻¹,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem bessel_sum {ι : Type*} (hU : IsOpen U) (s : Finset ι)
    {f : ι → Chart n → ℂ} (hf : ∀ i,ContDiffOn ℝ ∞ (f i) U) (k : ℕ) :
    EqOn (besselPower k (fun x ↦ ∑ i ∈ s,f i x)) (fun x ↦ ∑ i ∈ s,besselPower k (f i) x) U := by
  induction k with
  | zero => exact fun _ _ ↦ rfl
  | succ k ih =>
    intro y hy
    simp only [besselPower,besselStep,Finset.sum_add_distrib,ih hy]
    rw [← Finset.mul_sum]
    congr 2
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    exact (diff_congr hU ih [i,i] hy).trans
      (diff_sum hU s (fun j ↦ bessel_smooth hU (hf j) k) [i,i] hy)

theorem bessel_congr (hU : IsOpen U) {f g : Chart n → ℂ} (h : EqOn f g U)
    (k : ℕ) : EqOn (besselPower k f) (besselPower k g) U := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro y hy
    simp only [besselPower,besselStep,ih hy]
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ diff_congr hU ih [i,i] hy

end ANNS.EllipticLocal
