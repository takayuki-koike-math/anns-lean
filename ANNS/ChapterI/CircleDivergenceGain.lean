module

public import ANNS.ChapterI.CircleMultiplierAdjoint

/-! # A one-order Sobolev gain from a divergence-form Fourier identity

Integrating the equation m times recovers the leading coefficient field.
Every lower-order term gains at least one Sobolev order. This proof works
with actual Hilbert vectors and keeps the missing constant Fourier mode.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev

theorem coefficient_sub (k : ℕ) (u v : Space k) (n : ℤ) :
    coefficient k (u-v) n=coefficient k u n-coefficient k v n := by
  simp [coefficient,sub_div]

theorem coefficient_fin_sum (k N : ℕ) (u : Fin N → Space k) (n : ℤ) :
    coefficient k (∑ i,u i) n=∑ i,coefficient k (u i) n := by
  induction N with
  | zero => simp [coefficient]
  | succ N ih =>
      rw [Fin.sum_univ_castSucc,coefficient_add,ih,Fin.sum_univ_castSucc]

theorem derivative_power_divide {m j : ℕ} (hjm : j ≤ m) {z : ℂ} (hz : z ≠ 0) (v : ℂ) :
    z^m*(v/z^(m-j))=z^j*v := by
  have hp : z^m=z^j*z^(m-j) := by rw [← pow_add,Nat.add_sub_of_le hjm]
  rw [hp]
  field_simp


theorem divergence_coefficient_gain (k m : ℕ) (hkm : k < m)
    (u : Fin (m+1) → Space k) (v : Space 0)
    (h : ∀ n : ℤ,(∑ j : Fin (m+1),((n : ℂ)*Complex.I)^j.val*coefficient k (u j) n)=coefficient 0 v n) :
    ∃ w : Space (k+1),coefficient (k+1) w=coefficient k (u (Fin.last m)) := by
  let z : Space (k+1) := lower (show k+1 ≤ 0+m by omega) (inverseDerivative 0 m v)
  let terms (j : Fin m) : Space (k+1) :=
    lower (show k+1 ≤ k+(m-j.val) by omega) (inverseDerivative k (m-j.val) (u j.castSucc))
  let w := z-(∑ j : Fin m,terms j)+constantVector (k+1) (coefficient k (u (Fin.last m)) 0)
  refine ⟨w,?_⟩
  funext n
  simp only [w,z,terms,coefficient_add,coefficient_sub,coefficient_fin_sum,lower_coefficient,
    inverseDerivative_coefficient,constantVector_coefficient]
  by_cases hn : n=0
  · simp [hn]
  · simp only [ite_eq_right hn,add_zero]
    have hn' : (n : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero
    apply mul_left_cancel₀ (pow_ne_zero m hn')
    rw [mul_sub,Finset.mul_sum,mul_div_cancel₀ _ (pow_ne_zero m hn')]
    have hs : (∑ j : Fin m,((n : ℂ)*Complex.I)^m*
        (coefficient k (u j.castSucc) n/((n : ℂ)*Complex.I)^(m-j.val)))=
        ∑ j : Fin m,((n : ℂ)*Complex.I)^j.val*coefficient k (u j.castSucc) n := by
      apply Finset.sum_congr rfl
      intro j _
      exact derivative_power_divide (Nat.le_of_lt j.isLt) hn' _
    rw [hs]
    have H := h n
    rw [Fin.sum_univ_castSucc] at H
    simp only [Fin.val_castSucc,Fin.val_last] at H
    linear_combination -H

theorem divergence_sobolev_domain (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) (u v : Space 0)
    (h : ∀ n : ℤ,(∑ j : Fin (m+1),((n : ℂ)*Complex.I)^j.val*
      coefficient 0 (multiplier 0 (a j) u) n)=coefficient 0 v n) :
    ∃ w : Space m,lower (Nat.zero_le m) w=u := by
  have hall : ∀ k : ℕ,k ≤ m → ∃ w : Space k,lower (Nat.zero_le k) w=u := by
    intro k
    induction k with
    | zero => intro _; exact ⟨u,by rw [lower_self]⟩
    | succ k ih =>
        intro hkm
        obtain ⟨w,hw⟩ := ih (by omega)
        have hc (j : Fin (m+1)) : coefficient k (multiplier k (a j) w)=
            coefficient 0 (multiplier 0 (a j) u) := by
          calc
            _ = coefficient 0 (lower (Nat.zero_le k) (multiplier k (a j) w)) :=
              (lower_coefficient (Nat.zero_le k) _).symm
            _ = _ := by rw [multiplier_lower,hw]
        obtain ⟨z,hz⟩ := divergence_coefficient_gain k m (by omega)
          (fun j ↦ multiplier k (a j) w) v (by intro n; simp only [hc]; exact h n)
        have hz' : lower (Nat.le_succ k) z=multiplier k (a (Fin.last m)) w := by
          apply coefficient_injective k
          rw [lower_coefficient,hz]
        let w' := multiplier (k+1) (reciprocal (a (Fin.last m)) ha) z
        have hw' : lower (Nat.le_succ k) w'=w := by
          dsimp only [w']
          rw [multiplier_lower,hz',multiplier_reciprocal]
        refine ⟨w',?_⟩
        rw [← lower_trans (Nat.zero_le k) (Nat.le_succ k),hw',hw]
  exact hall m (le_refl m)

end ANNS.CircleSobolev
