module

public import ANNS.ChapterIII.SamuelPivotSpan

/-! # ANNS III.2.71–72. Locating the shifted pivot at any index of the diagram -/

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

variable {N : Set (Multiset ι)}

/-- Every index of the diagram has a divisor among the pivots
of degree at most half the cutoff. -/
def SmallSlots (N : Set (Multiset ι)) (k : ℕ) : Prop :=
  ∀ s ∈ N, ∃ j : Positions N k, slot j ≤ s ∧ 2 * (slot j).card ≤ k

theorem SmallSlots.pick (q : SmallSlots N k) (e : s ∈ N) :
    ∃ (j : Positions N k) (t : Multiset ι), s = slot j + t ∧ chosen slot k j t := by
  by_cases h : s.card ≤ k
  · exact ⟨⟨⟨s,h⟩,e⟩,0,(add_zero _).symm,Or.inl rfl⟩
  obtain ⟨j,b,_⟩ := q s e
  obtain ⟨t,rfl⟩ := Multiset.le_iff_exists_add.mp b
  rw [Multiset.card_add] at h
  exact ⟨j,t,rfl,Or.inr (lt_of_not_ge h)⟩

variable [Fintype ι] {H : ℕ → ℕ}

theorem Window.slots (a₀ : Window ι H k) (h : N ∈ family ι H) :
    SmallSlots N k := by
  intro s e
  obtain ⟨t,u,v⟩ := has_vertex e
  have l := a₀.small N h t u
  exact ⟨⟨⟨t,by omega⟩,u.1⟩,v,l⟩

variable [IsLocalRing A] [IsNoetherianRing A]

theorem Axes.slots (w : Axes α ι) (o : MonomialOrder ι)
    (a₀ : Window ι (profile α I) k) : SmallSlots (w.diagram o I) k :=
  a₀.slots ⟨w.upper o I,(w.profile_eq o I).symm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
