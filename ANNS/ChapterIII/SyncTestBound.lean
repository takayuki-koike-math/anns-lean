module

public import ANNS.ChapterIII.SamuelSaturateResolution

/-! # ANNS III.2.71–72. Finite jet tests and vanishing of lower entries after any base quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open Samuel Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D I : Ideal A}
    {a x y : A} {ι σ τ : Type} {m n k d r C₀ : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {H : ℕ → ℕ}
variable {p : σ → Multiset ι} {z : σ → A}
variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable {w : Axes α ι} {o : MonomialOrder ι}
variable {Z : Positions (w.diagram o I) k → A}

/-- Every positive weight test up to the fixed cutoff is killed modulo D. -/
def TestBound (α : ℂ →+* A) (I : Ideal A) (H : ℕ → ℕ) (k C₀ : ℕ) (D : Ideal A) :=
  ∀ i : Tests H k C₀, minorIdeal α I k i.1.val i.2.val ≤ D

namespace TestBound

variable (b : TestBound α I H k C₀ D)
include b

theorem vanishing : Checks α I H k C₀ (Ideal.Quotient.mk D) 1 ⊥ := by
  intro i
  rw [Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap,Ideal.Quotient.eq_zero_iff_mem.mpr (b i hx)]
  exact Ideal.zero_mem _

theorem below_entry [Fintype σ] [DecidableEq σ] (e : Fintype.card (Cut ι k) ≤ C₀)
    (q : Square w I H k p z) (j : σ) (l : s.card < (p j).card) :
    w.normalized p z j s ∈ D := by
  have v := q.entry_bound (Checks.threshold w e b.vanishing) j s
  have t := Ideal.pow_le_self (Nat.sub_ne_zero_of_lt l) v
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.mem_bot.mp (Ideal.mul_le_right t))

theorem below_shift [Fintype σ] [DecidableEq σ] (e : Fintype.card (Cut ι k) ≤ C₀)
    (q : Square w I H k p z) (j : σ) (l : s.card < (p j+t).card) :
    push t (w.normalized p z j) s ∈ D := by
  by_cases h : t ≤ s
  · obtain ⟨u,rfl⟩ := Multiset.le_iff_exists_add.mp h
    obtain ⟨c,_,v⟩ := push_hit α u t
    rw [add_comm t u,v]
    rw [Multiset.card_add,Multiset.card_add] at l
    exact Ideal.mul_mem_left _ _ (b.below_entry e q j (by omega))
  rw [push_vanish h]
  exact Ideal.zero_mem _

end TestBound

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
