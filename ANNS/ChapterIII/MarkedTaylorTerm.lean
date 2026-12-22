module

public import ANNS.ChapterIII.MarkedHomogeneousCompare

/-! # ANNS III.2.71–72. Finite Taylor coefficients along the differences of two ring maps. -/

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

def offset (i : ι) : B := f (w.coord i) - g (w.coord i)

def term : ℕ → A → B
  | 0, a => g a
  | n+1, a =>
      (g.comp α) (((n+1 : ℕ) : ℂ)⁻¹) *
        ∑ i, offset w f g i * term n (w.dir i a)

theorem scale (n : ℕ) (a : A) :
    ((n+1 : ℕ) : B) * term w f g (n+1) a =
      ∑ i, offset w f g i * term w f g n (w.dir i a) := by
  have h : ((n+1 : ℕ) : B) * (g.comp α) (((n+1 : ℕ) : ℂ)⁻¹) = 1 := by
    rw [← map_natCast (g.comp α),← map_mul,mul_inv_cancel₀
      (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)),map_one]
  rw [term,← mul_assoc,h,one_mul]

theorem term_add (n : ℕ) (a b : A) :
    term w f g n (a+b) = term w f g n a + term w f g n b := by
  induction n generalizing a b with
  | zero => exact map_add _ _ _
  | succ n ih =>
    simp only [term,FieldDer.add,ih,mul_add,Finset.sum_add_distrib]

theorem term_zero (n : ℕ) : term w f g n 0 = 0 := by
  have h := term_add w f g n 0 0
  rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem term_const (n : ℕ) (c : ℂ) : term w f g (n+1) (α c) = 0 := by
  simp [term,FieldDer.constant,term_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
