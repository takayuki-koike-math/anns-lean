module

public import ANNS.ChapterIII.SamuelShiftBasic

/-! # ANNS III.2.71–72. The multiset action on derivative arrays -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}

theorem shift_commute :
    LeftCommutative (fun i (f : (Multiset ι → B) →ₗ[B] (Multiset ι → B)) =>
      (pushVar i).comp f) := by
  constructor
  intro i j f
  exact LinearMap.ext fun g => push_comm i j (f g)

/-- Multiplication by a monomial on derivative arrays. -/
def push (s : Multiset ι) : (Multiset ι → B) →ₗ[B] (Multiset ι → B) :=
  @Multiset.foldr ι _ (fun i f => (pushVar i).comp f) shift_commute LinearMap.id s

@[simp] theorem push_zero (g : Multiset ι → B) : push 0 g = g := rfl

theorem push_step (i : ι) (s : Multiset ι) (g : Multiset ι → B) :
    push (i ::ₘ s) g = pushVar i (push s g) := by
  unfold push
  rw [Multiset.foldr_cons]
  rfl

theorem push_add (s t : Multiset ι) (g : Multiset ι → B) :
    push (s+t) g = push s (push t g) := by
  induction s using Multiset.induction_on with
  | empty => rw [zero_add,push_zero]
  | cons i s ih => rw [Multiset.cons_add,push_step,ih,push_step]

theorem push_right (s t : Multiset ι) (g : Multiset ι → B) :
    push (s+t) g = push t (push s g) := by
  rw [add_comm,push_add]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
