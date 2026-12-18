module

public import Oka.ComponentsMap

/-! Locally finite families indexed with possible repetitions. Analyticity, containment, and removal of all members missing a fixed irreducible set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Components
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {Z E K L : Set X} {P Q W : Set Y} {p : Y} {I : Type}

variable (G : I → Set Y)

theorem shrink (l : LocallyFinite G) (J : I → Set Y) (i : ∀ t, J t ⊆ G t) : LocallyFinite J := by
  intro p
  obtain ⟨U,u,h⟩ := l p
  refine ⟨U,u,h.subset ?_⟩
  rintro j ⟨x,hx,v⟩
  exact ⟨x,i j hx,v⟩

theorem local_range (l : LocallyFinite G) : Local (Set.range G) := by
  intro p
  obtain ⟨U,u,h⟩ := l p
  refine ⟨U,u,((h.image G).preimage (f := fun Z : Set.range G => Z.val)
    Subtype.val_injective.injOn).subset ?_⟩
  rintro ⟨_,⟨j,rfl⟩⟩ v
  exact ⟨j,v,rfl⟩

variable (l : LocallyFinite G) (t : ∀ i, AnalyticSubset B (G i))
include l t

theorem analytic_union : AnalyticSubset B (⋃ i, G i) := by
  rw [← sUnion_range]
  apply (local_range G l).analytic
  rintro _ ⟨i,rfl⟩
  exact t i

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B)
include b

theorem member (a : AnalyticSubset B P) (r : Irreducible B P) (e : P ⊆ ⋃ i, G i) :
    ∃ i, P ⊆ G i := by
  rw [← sUnion_range] at e
  have h : ∀ L ∈ Set.range G, AnalyticSubset B L := by
    rintro _ ⟨i,rfl⟩
    exact t i
  obtain ⟨_,⟨i,rfl⟩,k⟩ := r.member b a (local_range G l) h e
  exact ⟨i,k⟩

theorem avoid (a : AnalyticSubset B P) (r : Irreducible B P) (e : ∀ i, ¬ P ⊆ G i) :
    closure (P \ ⋃ i, G i) = P :=
  r.dense b a (analytic_union G l t) (fun k => (not_exists.mpr e) (member G l t b a r k))
end Oka.Grauert.Components
