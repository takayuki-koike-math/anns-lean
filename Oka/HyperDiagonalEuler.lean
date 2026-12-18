module

public import Oka.HyperNaturalMorse

/-! Reindexing a bounded triangular Euler sum, with arbitrary integer lower and upper cohomological bounds. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 170000
variable (l u : ℤ) (k : ℕ) (V : ℤ → ℕ → ℕ)

theorem sign_shift (i : ℤ) (q : ℕ) : sign (i+q) = sign i * (-1 : ℤ)^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.cast_succ,← add_assoc,sign_step,ih,pow_succ,← mul_assoc,mul_neg_one]

def sumAlong (n : ℤ) := ∑ j ∈ Finset.Icc l n, V j (n-j).toNat

theorem sumAlong_zero (b : ∀ j i, l ≤ j → u < j ∨ k < i → V j i = 0) {n : ℤ} (e : u+k < n) :
    sumAlong l V n = 0 := by
  refine Finset.sum_eq_zero fun j h => ?_
  obtain ⟨m,r⟩ := Finset.mem_Icc.mp h
  exact b _ _ m (by omega)

theorem diagonal_euler (b : ∀ j i, l ≤ j → u < j ∨ k < i → V j i = 0) :
    euler l (u+k) (sumAlong l V) = ∑ j ∈ Finset.Icc l u, sign j * alternating k (V j) := by
  unfold euler sumAlong alternating
  simp only [Nat.cast_sum,Finset.mul_sum]
  rw [Finset.sum_sigma',← Finset.sum_product']
  refine Finset.sum_bij_ne_zero (fun x _ _ => (x.2,(x.1-x.2).toNat)) ?_ ?_ ?_ ?_
  · rintro ⟨n,j⟩ h g
    simp only [Finset.mem_sigma,Finset.mem_Icc] at h
    have v : ¬(u < j ∨ k < (n-j).toNat) := by
      intro d
      exact g (by simp only [b j _ h.2.1 d,Nat.cast_zero,mul_zero])
    simp only [Finset.mem_product,Finset.mem_range,Finset.mem_Icc]
    omega
  · rintro ⟨n,j⟩ h _ ⟨m,y⟩ e _ g
    simp only [Finset.mem_sigma,Finset.mem_Icc,Prod.mk.injEq] at h e g
    have : n = m := by omega
    have : j = y := by omega
    subst m y
    rfl
  · rintro ⟨j,i⟩ h v
    simp only [Finset.mem_product,Finset.mem_Icc,Finset.mem_range] at h
    have e : (j+(i : ℤ)-j).toNat = i := by omega
    refine ⟨⟨j+i,j⟩,?_,?_,?_⟩
    · simp only [Finset.mem_sigma,Finset.mem_Icc]
      omega
    · simpa only [e,sign_shift,mul_assoc] using v
    · simp only [e]
  · rintro ⟨n,j⟩ h _
    simp only [Finset.mem_sigma,Finset.mem_Icc] at h
    have e := sign_shift j (n-j).toNat
    rw [show j + ((n-j).toNat : ℤ) = n by omega] at e
    rw [e,mul_assoc]
end Oka.Grauert.Hyper.Numeric
