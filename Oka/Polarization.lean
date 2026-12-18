module

public import Oka.PolarizationDifference

/-! Polarization of powers in ideals, including the factorial in mixed characteristic. -/

@[expose] public section
noncomputable section
namespace Oka.Polarization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Polynomial
variable {A : Type} [CommRing A] {I K : Ideal A} {n : ℕ} {P : A[X]}

theorem leading (h : P.natDegree ≤ n) (e : ∀ x ∈ K, P.eval x ∈ I) :
    ∀ a ∈ K ^ n, (↑n.factorial : A) * P.coeff n * a ∈ I := by
  induction n generalizing P with
  | zero =>
    intro a _
    simpa [coeff_zero_eq_eval_zero] using I.mul_mem_right a (e 0 K.zero_mem)
  | succ n ih =>
    rw [pow_succ]
    intro x hx
    refine Submodule.mul_induction_on (C := fun z => (↑(n + 1).factorial : A) *
      P.coeff (n + 1) * z ∈ I) hx ?_ ?_
    · intro v hv w hw
      have t : ∀ x ∈ K, eval x (taylor w P - P) ∈ I := by
        intro x hx
        rw [eval_sub, taylor_apply, eval_comp, eval_add, eval_X, eval_C]
        exact I.sub_mem (e _ (K.add_mem hx hw)) (e _ hx)
      have a := ih (degree h w) t v hv
      rw [coefficient h] at a
      rw [Nat.factorial_succ, Nat.cast_mul]
      convert a using 1
      ring
    · intro z y hz hy
      rw [mul_add]
      exact I.add_mem hz hy

theorem factorial (h : ∀ x ∈ K, x ^ n ∈ I) :
    ∀ a ∈ K ^ n, (↑n.factorial : A) * a ∈ I := by
  have d : (X ^ n : A[X]).natDegree ≤ n := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp [coeff_X_pow, hi.ne']
  have m : ∀ x ∈ K, eval x (X ^ n) ∈ I := by simpa using h
  simpa [coeff_X_pow_self] using leading d m

theorem power_iff (unit : IsUnit (↑n.factorial : A)) :
    K ^ n ≤ I ↔ ∀ x ∈ K, x ^ n ∈ I :=
  ⟨fun h _ hx => h (Ideal.pow_mem_pow hx n), fun e x hx =>
    (I.unit_mul_mem_iff_mem unit).mp (factorial e x hx)⟩
end Oka.Polarization
