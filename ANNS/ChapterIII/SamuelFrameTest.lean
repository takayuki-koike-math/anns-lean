module

public import ANNS.ChapterIII.SamuelFrameOperator

/-! # ANNS III.2.71–72. Detecting powers by mixed partials -/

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

theorem estimate (s : Multiset ι) (h : a ∈ P ^ (k+s.card)) :
    w.op s a ∈ P ^ k := by
  induction s using Multiset.induction_on generalizing k with
  | empty => exact h
  | cons i s ih =>
    rw [step]
    apply FieldDer.estimate
    apply ih
    rwa [Multiset.card_cons,← Nat.add_assoc,Nat.add_right_comm] at h

theorem test :
    a ∈ maximalIdeal A ^ (k+1) ↔
      ∀ s : Multiset ι, s.card ≤ k → w.op s a ∈ maximalIdeal A := by
  constructor
  · intro h s hs
    rw [← pow_one (maximalIdeal A)]
    apply w.estimate
    exact Ideal.pow_le_pow_right (by omega : 1+s.card ≤ k+1) h
  intro e
  induction k generalizing a with
  | zero =>
    rw [zero_add,pow_one]
    exact e 0 le_rfl
  | succ k ih =>
    apply w.toFrame.raise (ih fun s hs => e s (by omega))
    intro i
    apply ih
    intro s hs
    rw [← w.last]
    exact e _ (by rw [Multiset.card_cons]; omega)

theorem constant (c : ℂ) (h : s ≠ 0) : w.op s (α c) = 0 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons i s _ => rw [last,FieldDer.constant,zero]

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
