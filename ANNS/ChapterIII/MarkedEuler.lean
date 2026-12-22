module

public import ANNS.ChapterIII.MarkedDifferential

/-! # ANNS III.2.71–72. Euler operators on a normal coordinate system of any rank -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

open SurfaceDescent.Curve
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}

variable [Fintype ι]

structure Frame (α : ℂ →+* A) (P : Ideal A) (ι : Type) where
  coord : ι → A
  gen : P = Ideal.span (range coord)
  dir : ι → FieldDer α
  delta : ∀ i j, dir i (coord j) = if i = j then 1 else 0

namespace Frame
variable (w : Frame α P ι)

omit [Fintype ι] in
theorem inside (i : ι) : w.coord i ∈ P := w.gen.ge (Ideal.subset_span (mem_range_self i))

def euler (x : A) := ∑ i, w.coord i * w.dir i x

theorem euler_add (a b : A) : w.euler (a+b) = w.euler a + w.euler b := by
  simp only [euler,FieldDer.add,mul_add,Finset.sum_add_distrib]

theorem euler_mul (a b : A) : w.euler (a*b) = a * w.euler b + b * w.euler a := by
  simp only [euler,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [FieldDer.mul]
  ring

theorem euler_coord (i : ι) : w.euler (w.coord i) = w.coord i := by
  simp [euler,w.delta]

theorem euler_mem (x : A) : w.euler x ∈ P :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (w.inside i)

theorem linear (hx : x ∈ P) : w.euler x - x ∈ P ^ 2 := by
  rw [w.gen] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    rw [w.euler_coord,sub_self]
    exact Ideal.zero_mem _
  | zero =>
    simp [euler,FieldDer.zero]
  | add u v _ _ hu hv =>
    rw [w.euler_add,add_sub_add_comm]
    exact Ideal.add_mem _ hu hv
  | smul u v hv ih =>
    change w.euler (u*v) - u*v ∈ _
    rw [w.euler_mul,add_sub_right_comm,← mul_sub]
    apply Ideal.add_mem _ (Ideal.mul_mem_left _ u ih)
    rw [pow_two]
    exact Ideal.mul_mem_mul (w.gen.ge hv) (w.euler_mem _)

theorem homogeneous (hx : x ∈ P ^ n) :
    w.euler x - (n : A) * x ∈ P ^ (n+1) := by
  induction n generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul,sub_zero,zero_add,pow_one]
    exact w.euler_mem _
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.smul_induction_on (I := P) (N := P ^ n)
      (p := fun z => w.euler z - ((n+1 : ℕ) : A) * z ∈ P ^ (n+1+1)) hx ?_ ?_
    · intro u hu v hv
      have he : w.euler (u*v) - ((n+1 : ℕ) : A) * (u*v) =
          u * (w.euler v - (n : A) * v) + v * (w.euler u - u) := by
        rw [w.euler_mul,Nat.cast_add,Nat.cast_one]
        ring
      change w.euler (u*v) - ((n+1 : ℕ) : A) * (u*v) ∈ _
      rw [he]
      apply Ideal.add_mem
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hu (ih hv)
      · rw [show n+1+1 = n+2 from rfl,pow_add]
        exact Ideal.mul_mem_mul hv (w.linear hu)
    intro u v hu hv
    rw [w.euler_add,mul_add,add_sub_add_comm]
    exact Ideal.add_mem _ hu hv

end Frame

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
