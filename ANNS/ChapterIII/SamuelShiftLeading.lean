module

public import ANNS.ChapterIII.SamuelShiftValue

/-! # ANNS III.2.71–72. Shifts preserve weights and translate leading indices -/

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

theorem Weight.single_shift (e : Weight J k g) (i : ι) :
    Weight J (k+1) (pushVar i g) := by
  intro s
  by_cases p : i ∈ s
  · obtain ⟨s,rfl⟩ := Multiset.exists_cons_of_mem p
    rw [push_cons,Multiset.card_cons,Nat.add_sub_add_right,nsmul_eq_mul]
    exact Ideal.mul_mem_left _ _ (e s)
  rw [push_miss p]
  exact Ideal.zero_mem _

theorem Weight.shift_by (e : Weight J k g) (t : Multiset ι) :
    Weight J (k+t.card) (push t g) := by
  induction t using Multiset.induction_on with
  | empty => rwa [Multiset.card_zero,add_zero,push_zero]
  | cons i t ih =>
    rw [Multiset.card_cons,← add_assoc,push_step]
    exact ih.single_shift i

variable [IsLocalRing B] {o : MonomialOrder ι}

/-- A unit at the designated index and entries in the maximal ideal before it. -/
structure HeadAt (o : MonomialOrder ι) (s : Multiset ι) (g : Multiset ι → B) : Prop where
  unit : IsUnit (g s)
  earlier : ∀ t, key o t < key o s → g t ∈ maximalIdeal B

theorem HeadAt.shift_by (h : HeadAt o s g) (β : ℂ →+* B) (t : Multiset ι) :
    HeadAt o (s+t) (push t g) := by
  constructor
  · obtain ⟨c,hc,a⟩ := push_hit β s t
    rw [a]
    exact hc.mul h.unit
  intro u hu
  by_cases a : t ≤ u
  · obtain ⟨v,rfl⟩ := Multiset.le_iff_exists_add.mp a
    rw [add_comm t v] at hu ⊢
    obtain ⟨c,_,a⟩ := push_hit β v t
    rw [a]
    exact Ideal.mul_mem_left _ _ (h.earlier v ((key_shift o t).mp hu))
  rw [push_vanish a]
  exact Ideal.zero_mem _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
