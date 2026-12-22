module

public import ANNS.ChapterIII.MarkedTaylorCoordinate

/-! # ANNS III.2.71–72. The recurrence for the finite Taylor remainder. -/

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

/-- The difference between f and the terms of degrees strictly below n. -/
def remainder : ℕ → A → B
  | 0, a => f a
  | n+1, a => remainder n a - term w f g n a

theorem remainder_add (a b : A) (n : ℕ) :
    remainder w f g n (a+b) = remainder w f g n a + remainder w f g n b := by
  induction n with
  | zero => exact map_add _ _ _
  | succ n ih => rw [remainder,ih,term_add,add_sub_add_comm,remainder,remainder]

theorem remainder_const (h : ∀ c, f (α c) = g (α c)) (c : ℂ) (n : ℕ) :
    remainder w f g (n+1) (α c) = 0 := by
  induction n with
  | zero => exact sub_eq_zero.mpr (h c)
  | succ n ih => rw [remainder,ih,term_const,sub_zero]

theorem remainder_coord (j : ι) (a : A) (n : ℕ) :
    remainder w f g (n+1) (w.coord j * a) =
      g (w.coord j) * remainder w f g (n+1) a + offset w f g j * remainder w f g n a := by
  induction n with
  | zero =>
    simp only [remainder,term,offset,map_mul]
    ring
  | succ n ih =>
    rw [remainder,ih,term_coord]
    rw [show remainder w f g (n+1+1) a = remainder w f g (n+1) a - term w f g (n+1) a from rfl,
      show remainder w f g (n+1) a =
      remainder w f g n a - term w f g n a from rfl]
    ring

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
