module

public import ANNS.ChapterIII.SamuelCompactLimit

/-! # ANNS III.2.71–72. Comparison and stabilization of the finite ranks -/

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

open Filter Topology
variable [Fintype ι] {D G : Set (Multiset ι)} {N : ℕ → Set (Multiset ι)}

theorem counts_mono (h : D ⊆ G) : counts D ≤ counts G :=
  fun _ => Fintype.card_subtype_mono _ _ fun _ a => h a

theorem counts_strict (h : D ⊆ G) (p : s ∈ G) (r : s ∉ D) (a : s.card ≤ k) :
    counts D k < counts G k := by
  let f : Positions D k → Positions G k := fun t => ⟨t.val,h t.property⟩
  have e : Function.Injective f := fun _ _ t => Subtype.ext (congrArg (fun q : Positions G k => q.val) t)
  refine Fintype.card_lt_of_injective_not_surjective f e ?_
  intro u
  obtain ⟨t,e⟩ := u ⟨⟨s,a⟩,p⟩
  have l : t.val.val = s := congrArg (fun q => q.val.val) e
  exact r (l ▸ t.property)

theorem counts_ext (h : D ⊆ G) (e : counts D = counts G) : D = G := by
  refine h.antisymm ?_
  intro s hs
  by_contra r
  exact (counts_strict h hs r le_rfl).ne (congrFun e s.card)

theorem counts_local (e : ∀ s : Cut ι k, s.val ∈ D ↔ s.val ∈ G) :
    counts D k = counts G k := by
  apply Nat.le_antisymm
  · exact Fintype.card_subtype_mono _ _ fun s h => (e s).mp h
  exact Fintype.card_subtype_mono _ _ fun s h => (e s).mpr h

theorem Stabilizes.rank (e : Stabilizes N D) (k : ℕ) :
    ∀ᶠ j in atTop, counts (N j) k = counts D k := by
  have u : ∀ᶠ j in atTop, ∀ s : Cut ι k, s.val ∈ N j ↔ s.val ∈ D :=
    eventually_all.mpr fun s => e s.val
  exact u.mono fun _ h => counts_local h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
