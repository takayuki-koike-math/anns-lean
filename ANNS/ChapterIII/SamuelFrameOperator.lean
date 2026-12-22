module

public import ANNS.ChapterIII.SamuelFrameBracket

/-! # ANNS III.2.71–72. Higher derivatives indexed by a multiset -/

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

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)

namespace Axes

def op (s : Multiset ι) (a : A) : A :=
  @Multiset.foldr ι A (fun i b => w.dir i b) (commute w.toFrame w.coeff) a s

@[simp] theorem empty (a : A) : w.op 0 a = a := rfl

@[simp] theorem step (i : ι) (s : Multiset ι) (a : A) :
    w.op (i ::ₘ s) a = w.dir i (w.op s a) := by
  unfold op
  rw [Multiset.foldr_cons]

theorem compose (s t : Multiset ι) (a : A) : w.op (s+t) a = w.op s (w.op t a) := by
  unfold op
  rw [Multiset.foldr_add]

theorem last (i : ι) (s : Multiset ι) (a : A) :
    w.op (i ::ₘ s) a = w.op s (w.dir i a) := by
  rw [← Multiset.singleton_add,add_comm,w.compose]
  rfl

@[simp] theorem zero (s : Multiset ι) : w.op s 0 = 0 := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons i s ih => rw [step,ih,FieldDer.zero]

theorem add (s : Multiset ι) (a b : A) : w.op s (a+b) = w.op s a + w.op s b := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons i s ih => rw [step,ih,FieldDer.add,step,step]

theorem scale (s : Multiset ι) (c : ℂ) (a : A) : w.op s (α c * a) = α c * w.op s a := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons i s ih => rw [step,ih,FieldDer.mul,FieldDer.constant,mul_zero,add_zero,step]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
