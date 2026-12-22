module

public import ANNS.ChapterIII.SamuelDiagramKey

/-! # ANNS III.2.71–72. The upward diagram of an ideal -/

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
variable (o : MonomialOrder ι)

namespace Axes

/-- Nonzero initial derivative and vanishing of every earlier one. -/
def Leading (s : Multiset ι) (a : A) : Prop :=
  w.op s a ∉ maximalIdeal A ∧ ∀ t, key o t < key o s → w.op t a ∈ maximalIdeal A

def diagram (I : Ideal A) : Set (Multiset ι) :=
  {s | ∃ a ∈ I, w.Leading o s a}

theorem leading_shift (e : w.Leading o s a) (i : ι) :
    w.Leading o (i ::ₘ s) (w.coord i * a) := by
  refine ⟨fun h => e.1 ((w.shift i s a).mp h),?_⟩
  intro t h
  by_cases ht : i ∈ t
  · obtain ⟨u,rfl⟩ := Multiset.exists_cons_of_mem ht
    exact (w.shift i u a).mpr (e.2 _ ((key_cons o i).mp h))
  rw [w.miss ht]
  exact Ideal.mul_mem_right _ _ (w.toFrame.inside i)

theorem upper (I : Ideal A) : IsUpperSet (w.diagram o I) := by
  intro s t e h
  obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp e
  clear e
  rw [add_comm]
  induction u using Multiset.induction_on with
  | empty => rwa [zero_add]
  | cons i u ih =>
    obtain ⟨a,ha,l⟩ := ih
    rw [Multiset.cons_add]
    exact ⟨w.coord i * a,Ideal.mul_mem_left _ _ ha,w.leading_shift o l i⟩

theorem leading_order (e : w.Leading o s a) :
    a ∈ maximalIdeal A ^ s.card ∧ a ∉ maximalIdeal A ^ (s.card+1) := by
  refine ⟨?_,fun h => e.1 ((w.test.mp h) s le_rfl)⟩
  cases h : s.card with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ k =>
    apply w.test.mpr
    intro t ht
    exact e.2 _ ((key_lt o).mpr (.inl (by omega)))

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
