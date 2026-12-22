module

public import ANNS.ChapterIII.SamuelLogAt

/-! # ANNS III.2.71–72. First-order triangular corrections in a differential array -/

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

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B}
variable {w : Transport β ι}
variable {L : List ι}

namespace Transport

variable (w)

/-- An ordered list suffices. Commutativity of these lifted operators is
not required, even for repeated visits to one exceptional component. -/
def read : List ι → (Multiset ι → B) → B
  | [], g => g 0
  | i::l, g => read l (w.act i g)

theorem read_add (l : List ι) (g₁ g₂ : Multiset ι → B) :
    w.read l (g₁ + g₂) = w.read l g₁ + w.read l g₂ := by
  induction l generalizing g₁ g₂ with
  | nil => rfl
  | cons i l ih => rw [read,act_add,ih,read,read]

theorem read_const (l : List ι) (z : ℂ) (g : Multiset ι → B) :
    w.read l (β z • g) = β z * w.read l g := by
  induction l generalizing g with
  | nil => rfl
  | cons i l ih => rw [read,act_const,ih,read]

variable {w} in
theorem read_mem (h : g ∈ w.space J) (l : List ι) : w.read l g ∈ J := by
  induction l generalizing g with
  | nil => exact Transport.constant h
  | cons i l ih => exact ih (Transport.act_mem h i)

theorem first_order (i : ι) (g : Multiset ι → B) (s : Multiset ι)
    (a : g s ∈ J ^ (k+1)) : w.act i g s - g (i ::ₘ s) ∈ J ^ k := by
  rw [act,sub_right_comm,add_sub_cancel_left]
  exact (J ^ k).sub_mem (Ideal.mul_mem_left _ _
    (Ideal.pow_le_pow_right (Nat.le_succ k) a)) ((w.dir i).estimate a)

end Transport

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
