module

public import ANNS.ChapterIII.MarkedTaylorTerm

/-! # ANNS III.2.71–72. A coordinate multiplication rule without commuting mixed derivatives. -/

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

theorem scale_coord (j : ι) (a : A) (n : ℕ) :
    ((n+1 : ℕ) : B) * term w f g (n+1) (w.coord j * a) =
      (∑ i, offset w f g i * term w f g n (w.coord j * w.dir i a)) +
        offset w f g j * term w f g n a := by
  rw [scale]
  simp only [FieldDer.mul,term_add,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single j]
  · simp [w.delta]
  · intro i _ h
    simp [w.delta,h,term_zero]
  simp

theorem term_coord (j : ι) (a : A) (n : ℕ) :
    term w f g (n+1) (w.coord j * a) =
      g (w.coord j) * term w f g (n+1) a + offset w f g j * term w f g n a := by
  induction n generalizing a with
  | zero =>
    apply (cast_unit (g.comp α) 0).mul_left_cancel
    rw [scale_coord,mul_add,mul_left_comm _ (g _),scale]
    simp only [Finset.mul_sum,term, map_mul,Nat.zero_add,Nat.cast_one,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  | succ n ih =>
    apply (cast_unit (g.comp α) (n+1)).mul_left_cancel
    rw [scale_coord,mul_add,mul_left_comm _ (g _),scale]
    simp only [ih,mul_add,Finset.sum_add_distrib]
    have aux (c : B) (k : ℕ) :
        ∑ i, offset w f g i * (c * term w f g k (w.dir i a)) =
          c * (((k+1 : ℕ) : B) * term w f g (k+1) a) := by
      rw [scale,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [aux,aux,← scale]
    push_cast
    ring

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Taylor
