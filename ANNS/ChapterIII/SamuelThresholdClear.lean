module

public import ANNS.ChapterIII.SamuelCostImprove

/-! # ANNS III.2.71–72. Clearing a prescribed exceptional power -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}
variable {H H₁ : ℕ → ℕ} {N : Set (Multiset ι)} {ν : σ → ℕ}

variable {L J : Ideal B} {b c ε : B}

/-- After removing the exceptional divisor, the coefficient has
order at least the remaining weight with respect to L. -/
def Clears (ε : B) (L : Ideal B) (n r : ℕ) (b : B) : Prop :=
  b ∈ (Ideal.span {ε} * L)^(n-r)

namespace Clears

theorem low (h : n ≤ r) : Clears ε L n r b := by
  simp [Clears,Nat.sub_eq_zero_of_le h]

theorem weak (h : Clears ε L n r b) {L₁ : Ideal B} (l : L ≤ L₁) :
    Clears ε L₁ n r b :=
  Ideal.pow_right_mono (Ideal.mul_mono_right l) _ h

theorem divide (h : Clears ε L n r b) :
    ∃ c ∈ L^(n-r), ε^n * c = ε^r * b := by
  rcases le_total n r with l | l
  · refine ⟨ε^(r-n) * b,by simp [Nat.sub_eq_zero_of_le l],?_⟩
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l]
  rw [Clears,mul_pow,Ideal.span_singleton_pow,Ideal.mem_span_singleton_mul] at h
  obtain ⟨c,t,rfl⟩ := h
  exact ⟨c,t,by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le l]⟩

theorem of_divide (a : ε ∈ B⁰) (hc : c ∈ L^(n-r)) (e : ε^n * c = ε^r * b) :
    Clears ε L n r b := by
  rcases le_total n r with l | l
  · exact low l
  rw [Clears,mul_pow,Ideal.span_singleton_pow,Ideal.mem_span_singleton_mul]
  refine ⟨c,hc,(mul_cancel_left_mem_nonZeroDivisors (pow_mem a r)).mp ?_⟩
  rwa [← mul_assoc,← pow_add,Nat.add_sub_of_le l]

theorem obstruction [IsLocalRing B] (h : Clears ε L n r b) (l : r < n)
    (a : ε ∈ maximalIdeal B ∨ L ≤ maximalIdeal B) : b ∈ maximalIdeal B := by
  have t : Ideal.span {ε} * L ≤ maximalIdeal B :=
    a.elim (fun u => Ideal.mul_le_left.trans ((Ideal.span_singleton_le_iff_mem _).mpr u))
      (fun u => Ideal.mul_le_right.trans u)
  exact t (Ideal.pow_le_self (Nat.sub_ne_zero_of_lt l) h)

end Clears

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
