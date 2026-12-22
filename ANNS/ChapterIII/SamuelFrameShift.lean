module

public import ANNS.ChapterIII.SamuelFrameTest

/-! # ANNS III.2.71–72. Translation of jet indices by multiplication -/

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

theorem miss (h : i ∉ s) (a : A) : w.op s (w.coord i*a) = w.coord i * w.op s a := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons j s ih =>
    rw [Multiset.mem_cons,not_or] at h
    rw [step,ih h.2,FieldDer.mul,w.delta,ite_eq_right (Ne.symm h.1),mul_zero,add_zero,step]

theorem next (i : ι) (s : Multiset ι) (a : A) :
    w.op (i ::ₘ s) (w.coord i*a) =
      w.coord i * w.op (i ::ₘ s) a + (s.count i + 1) • w.op s a := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [step,step,empty,FieldDer.mul,w.delta]
    simp
  | cons j s ih =>
    rw [Multiset.cons_swap i j s,step,ih,FieldDer.add,FieldDer.mul,w.delta]
    have t (r : ℕ) (v : A) : w.dir j (r • v) = r • w.dir j v := map_nsmul (w.dir j).op _ _
    rw [t,step,step]
    by_cases e : j = i
    · subst j
      rw [ite_eq_left rfl,mul_one,Multiset.count_cons_self,step]
      simp only [succ_nsmul]
      abel
    rw [ite_eq_right e,mul_zero,add_zero,Multiset.count_cons_of_ne (Ne.symm e),step,step]

theorem shift (i : ι) (s : Multiset ι) (a : A) :
    w.op (i ::ₘ s) (w.coord i*a) ∈ maximalIdeal A ↔ w.op s a ∈ maximalIdeal A := by
  rw [w.next,nsmul_eq_mul]
  have h := Ideal.mul_mem_right (w.op (i ::ₘ s) a) (maximalIdeal A) (w.toFrame.inside i)
  constructor
  · intro e
    have t := (maximalIdeal A).sub_mem e h
    rw [add_sub_cancel_left,mul_comm] at t
    exact SurfaceDescent.cancel_unit (cast_unit α _) t
  intro e
  exact (maximalIdeal A).add_mem h (Ideal.mul_mem_left _ _ e)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
