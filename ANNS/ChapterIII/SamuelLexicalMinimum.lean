module

public import ANNS.ChapterIII.SamuelLexicalOpen

/-! # ANNS III.2.71–72. A lexicographic minimum on every nonempty compact set -/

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
variable {H : ℕ → ℕ}
variable {P₁ P₂ P₃ : ℕ → ℕ}
variable {X : Type} [TopologicalSpace X] {F : X → ℕ → ℕ} {K : Set X}

omit [Fintype ι] in
theorem LowerRanks.minimum (l : LowerRanks F) (c : IsCompact K) (h : K.Nonempty) :
    ∃ x ∈ K, ∀ y ∈ K, AtLeast (F y) (F x) := by
  let T : K → Set X := fun y => {x | Better (F x) (F y.val)}ᶜ
  have g (s : Finset K) : (K ∩ ⋂ i ∈ s, T i).Nonempty := by
    by_cases e : s.Nonempty
    · obtain ⟨x,_,r⟩ := s.exists_min_image (fun i => toLex (F i.val)) e
      exact ⟨x.val,x.property,mem_iInter₂.mpr (fun y hy => not_lt_of_ge (r y hy))⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp e]
    simpa using h
  obtain ⟨x,a,t⟩ := c.inter_iInter_nonempty T (fun _ => (l.improved _).isClosed_compl) g
  exact ⟨x,a,fun y hy => le_of_not_gt (mem_iInter.mp t ⟨y,hy⟩)⟩

theorem Axes.realized [IsLocalRing A] [IsNoetherianRing A] (w : Axes α ι)
    (o : MonomialOrder ι) (I : Ideal A) : Realized ι (profile α I) :=
  ⟨w.diagram o I,w.upper o I,(w.profile_eq o I).symm⟩

theorem LowerRanks.minimal_realized (l : LowerRanks F)
    (r : ∀ x, Realized ι (F x)) (c : IsCompact K) (h : K.Nonempty) :
    ∃ H, Realized ι H ∧ K ⊆ {x | AtLeast (F x) H} ∧ ∃ x ∈ K, F x = H := by
  obtain ⟨x,hx,t⟩ := l.minimum c h
  exact ⟨F x,r x,fun y hy => t y hy,x,hx,rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
