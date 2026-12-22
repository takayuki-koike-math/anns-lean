module

public import ANNS.ChapterIII.MarkedGenerators

/-! # ANNS III.2.71–72. Division by a regular principal ideal, with uniqueness and a generator formula -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open Set IsLocalRing
open scoped Classical nonZeroDivisors
variable {A B : Type} [CommRing A] [CommRing B] {D P Q : Ideal A}
    {a x : A} {ι : Type} {m n k d : ℕ}

def divide (D P : Ideal A) : Ideal A := D.colon (P : Set A)

theorem mem_divide : x ∈ divide D P ↔ ∀ y ∈ P, y * x ∈ D := by
  rw [divide,Submodule.mem_colon]
  simp only [smul_eq_mul,SetLike.mem_coe,mul_comm x]

theorem mem_principal : x ∈ divide D (Ideal.span {a}) ↔ a * x ∈ D := by
  refine ⟨fun h => mem_divide.mp h _ (Ideal.subset_span (mem_singleton a)),?_⟩
  intro h
  apply mem_divide.mpr
  intro y hy
  obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hy
  rw [mul_comm a b,mul_assoc]
  exact D.mul_mem_left b h

theorem divide_exact (he : P = Ideal.span {a}) (h : D ≤ P) :
    P * divide D P = D := by
  subst P
  refine le_antisymm (Ideal.span_singleton_mul_le_iff.mpr fun _ h => mem_principal.mp h) ?_
  intro x hx
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp (h hx)
  exact Ideal.mem_span_singleton_mul.mpr ⟨z,mem_principal.mpr hx,rfl⟩

theorem divide_cancel (ha : a ∈ nonZeroDivisors A) (he : P = Ideal.span {a}) (Q : Ideal A) :
    divide (P * Q) P = Q := by
  subst P
  ext x
  rw [mem_principal,Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨y,hy,e⟩
    have he : y = x := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp ha).1 _ (by
      rw [mul_sub,e,sub_self]))
    exact he ▸ hy
  exact fun hx => ⟨x,hx,rfl⟩

theorem multiply_span (a : A) (s : ι → A) :
    Ideal.span {a} * Ideal.span (range s) = Ideal.span (range fun i => a * s i) := by
  rw [Ideal.span_mul_span]
  apply congrArg Ideal.span
  ext x
  constructor
  · rintro ⟨_,rfl,_,⟨i,rfl⟩,rfl⟩
    exact mem_range_self _
  rintro ⟨i,rfl⟩
  exact ⟨_,mem_singleton a,_,mem_range_self i,rfl⟩

theorem divide_generators (ha : a ∈ nonZeroDivisors A) (s : ι → A) :
    divide (Ideal.span (range fun i => a * s i)) (Ideal.span {a}) = Ideal.span (range s) := by
  rw [← multiply_span]
  exact divide_cancel ha rfl _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
