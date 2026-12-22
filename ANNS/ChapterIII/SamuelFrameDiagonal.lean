module

public import ANNS.ChapterIII.SamuelFrameShift

/-! # ANNS III.2.71–72. The derivative pairing with coordinate monomials -/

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

def monomial (t : Multiset ι) : A := (t.map w.coord).prod

theorem diagonal (s t : Multiset ι) :
    w.op s (w.monomial t) ∈ maximalIdeal A ↔ s ≠ t := by
  induction t using Multiset.induction_on generalizing s with
  | empty =>
    have l : w.monomial 0 = α 1 := by simp [monomial]
    rw [l]
    by_cases h : s = 0
    · subst s
      rw [empty,map_one]
      simp
    rw [w.constant _ h]
    exact iff_of_true (Ideal.zero_mem _) h
  | cons i t ih =>
    have l : w.monomial (i ::ₘ t) = w.coord i * w.monomial t := by simp [monomial]
    rw [l]
    by_cases h : i ∈ s
    · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem h
      rw [w.shift,ih,ne_eq,ne_eq,Multiset.cons_inj_right]
    rw [w.miss h]
    exact iff_of_true (Ideal.mul_mem_right _ _ (w.toFrame.inside i))
      (fun e => h (e.symm ▸ Multiset.mem_cons_self _ _))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
