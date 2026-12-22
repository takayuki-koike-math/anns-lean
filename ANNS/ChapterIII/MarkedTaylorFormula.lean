module

public import ANNS.ChapterIII.MarkedTaylorBound

/-! # ANNS III.2.71–72. The finite Taylor formula and the derivative ideal containing each term. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor

open Set IsLocalRing
open scoped Classical
open SurfaceDescent SurfaceDescent.Curve

variable {A B : Type} [CommRing A] [CommRing B] {α : ℂ →+* A} {P : Ideal A}
    {I J : Ideal B} {ι : Type} [Fintype ι]
    {n m k : ℕ} {x y : A}

variable (w : Frame α P ι) (f g : A →+* B)

theorem term_ideal {D : Ideal A} (h : x ∈ D)
    (v : ∀ i, offset w f g i ∈ J) (n : ℕ) :
    term w f g n x ∈ Ideal.map g (jet α D n) * J ^ n := by
  induction n generalizing D x with
  | zero =>
    rw [pow_zero,mul_one,jet,term]
    exact Ideal.mem_map_of_mem _ h
  | succ n ih =>
    rw [term,jet_shift,pow_succ,← mul_assoc]
    apply Ideal.mul_mem_left
    apply Ideal.sum_mem
    intro i _
    rw [mul_comm (offset w f g i)]
    exact Ideal.mul_mem_mul (ih (deriv_mem h (w.dir i))) (v i)

theorem remainder_sum (n : ℕ) (a : A) :
    remainder w f g n a = f a - ∑ j ∈ Finset.range n, term w f g j a := by
  induction n with
  | zero => simp [remainder]
  | succ n ih => rw [remainder,ih,Finset.sum_range_succ,sub_sub]

variable [IsLocalRing A] [IsLocalRing B] [IsNoetherianRing B]

theorem formula (w : Frame α (maximalIdeal A) ι)
    (c : Coeff α) (e : ∀ b, f (α b) = g (α b))
    (u : ∀ i, g (w.coord i) ∈ maximalIdeal B)
    (v : ∀ i, offset w f g i ∈ J) (n : ℕ) (a : A) :
    f a - ∑ j ∈ Finset.range n, term w f g j a ∈ J ^ n := by
  rw [← remainder_sum]
  exact remainder_mem f g w c e u v n a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
