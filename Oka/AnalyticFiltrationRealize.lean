module

public import Oka.AnalyticFiltrationStratum

/-! Simultaneous realization of generic conditions on actual reduced strata, also adapted to a constructible function. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.AnalyticFiltration
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 250000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension Constructible
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}
variable {x : X} {m : ℕ}
variable {R P : (Z : AnalyticSpace) → (Z ⟶ X) → Z → Prop}

theorem General.step (s : General X R) (a : AnalyticSubset X.A E) :
    ∃ F, AnalyticSubset X.A F ∧ F ⊆ E ∧ closure (E \ F) = E ∧
      ∃ A : Stratum X E (E \ F), ∀ z ∈ A.domain, R A.ambient A.inclusion z := by
  obtain ⟨Z,i,c,e,t⟩ := reduced_realization a
  obtain ⟨B,b,d,k⟩ := s Z i c t
  let U : Opens Z := ⟨Bᶜ,b.closed.isOpen_compl⟩
  have v : i.base '' Bᶜ = E \ i.base '' B := by
    rw [← e]
    refine Subset.antisymm (fun _ h => ⟨image_subset_range _ _ h,
      image_compl_subset c.closed.injective h⟩) ?_
    rintro _ ⟨⟨z,rfl⟩,h⟩
    exact ⟨z,fun r => h ⟨z,r,rfl⟩,rfl⟩
  refine ⟨_,remmert i.hol Z.atlas X.atlas c.proper b,(image_subset_range _ _).trans e.le,
    ?_,⟨Z,i,c,e,t,U,v⟩,k⟩
  apply Subset.antisymm (closure_minimal sdiff_subset a.closed)
  rw [← v]
  have j := image_closure_subset_closure_image (s := Bᶜ) i.base.hom.continuous
  rwa [d.closure_eq,image_univ,e] at j

theorem General.realize (s : General X R) :
    ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)),
      ∀ n, ∀ z ∈ (A n).domain, R (A n).ambient (A n).inclusion z := by
  obtain ⟨P,w⟩ := of_step (X := X) (fun E L =>
    ∃ A : Stratum X E L, ∀ z ∈ A.domain, R A.ambient A.inclusion z) (fun _ a => s.step a)
  choose A l using w
  exact ⟨P,A,l⟩

theorem General.adapt (s : General X R) (v : Stratified X H) :
    ∃ (P : AnalyticFiltration X) (A : ∀ n, Stratum X (P.level n) (P.layer n)), P.Adapted H ∧
      ∀ n, ∀ z ∈ (A n).domain, R (A n).ambient (A n).inclusion z := by
  obtain ⟨P,A,k⟩ := (s.and (general_constant v)).realize
  exact ⟨P,A,fun n => (A n).locally (fun z t => (k n z t).2),fun n z t => (k n z t).1⟩
end Oka.Grauert.AnalyticSpace.AnalyticFiltration
