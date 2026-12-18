module

public import Oka.ConstructibleCriterion
public import Oka.FibreDimensionClosed
public import Oka.AnalyticSpaceReduction

/-! Constructibility can be tested after pullback to reduced irreducible closed subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Constructible
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 285000
open Transfer Stein AnalyticSheaf AnalyticSpace AnalyticSets AnalyticDimension FibreDimension
open scoped ENat
variable {X Y Z W : AnalyticSpace} {E F L K S T : Set X} {D U : Set Y}
variable {f : X ⟶ Y} {n d q : ℕ}
variable {α β : Type} {H : X → α} {G : X → β}

theorem reduced_realization (a : AnalyticSubset X.A E) :
    ∃ (Z : AnalyticSpace) (i : Z ⟶ X), ClosedImmersion i ∧
      range i.base = E ∧ ∀ z : Z, IsReduced (Z.LocalRing z) := by
  let P := FibreDimension.equations a
  refine ⟨P.space.reduction,redMap P.space ≫ P.inclusion,
    (reduction_closed P.space).comp P.immersion,?_,fun z => Normalize.reduced_stalk P.space.A z⟩
  exact (Subtype.range_val (s := P.locus)).trans (equations_locus a)

theorem irreducible_of_range {i : Z ⟶ X} (w : ClosedImmersion i)
    (e : range i.base = E) (r : Irreducible X.A E) : Irreducible Z.A univ := by
  subst E
  obtain ⟨_,z,rfl⟩ := r.1
  refine ⟨⟨z,trivial⟩,?_⟩
  intro S T s t b
  have l : range i.base ⊆ i.base '' S ∪ i.base '' T := by
    rintro _ ⟨p,rfl⟩
    rcases b (mem_univ p) with g | g
    · exact Or.inl ⟨p,g,rfl⟩
    exact Or.inr ⟨p,g,rfl⟩
  have k (L : Set Z) (u : range i.base ⊆ i.base '' L) : univ ⊆ L := by
    intro p _
    obtain ⟨v,hv,j⟩ := u (mem_range_self p)
    exact w.closed.injective j ▸ hv
  exact (r.2 _ _ (remmert i.hol Z.atlas X.atlas w.proper s)
    (remmert i.hol Z.atlas X.atlas w.proper t) l).imp (k S) (k T)

theorem of_reduced (h : ∀ (Z : AnalyticSpace) (i : Z ⟶ X), ClosedImmersion i →
    Irreducible Z.A univ → (∀ z : Z, IsReduced (Z.LocalRing z)) →
    ∃ (b : α) (F : Set Z), AnalyticSubset Z.A F ∧ Fᶜ.Nonempty ∧
      ∀ z ∉ F, H (i.base z) = b) : Stratified X H := by
  apply of_generic
  intro E a r
  obtain ⟨Z,i,w,e,c⟩ := reduced_realization a
  obtain ⟨b,F,t,⟨z,g⟩,l⟩ := h Z i w (irreducible_of_range w e r) c
  subst E
  refine ⟨b,i.base '' F,remmert i.hol Z.atlas X.atlas w.proper t,
    ⟨image_subset_range _ _,?_⟩,?_⟩
  · intro d
    obtain ⟨v,hv,j⟩ := d (mem_range_self z)
    exact g (w.closed.injective j ▸ hv)
  rintro _ ⟨⟨v,rfl⟩,u⟩
  exact l v fun x => u ⟨v,x,rfl⟩
end Oka.Grauert.AnalyticSpace.Constructible
