module

public import ANNS.ChapterIII.SyncEmbeddingOmit

/-! # ANNS III.2.71–72. Choosing compact neighborhoods with specified projection equations -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}
variable {p : A.carrierSpace ⟶ P} {q₀ : B.carrierSpace ⟶ Q}
    {p₁ : A₁.carrierSpace ⟶ U} {q₁ : B₁.carrierSpace ⟶ V}
    {x : A.carrierSpace.space} {y : B.carrierSpace.space}
    {x₁ : A₁.carrierSpace.space} {y₁ : B₁.carrierSpace.space}
    {c : SharedOpen A.carrierSpace B.carrierSpace}
variable {α : SheetPresentation n R P} {β : SheetPresentation n S Q}
    {α₁ : SheetPresentation n T U} {β₁ : SheetPresentation n L V}
    {α₂ : SheetPresentation n N X} {β₂ : SheetPresentation n O Y}
    {I : Set P.space} {J₀ : Set Q.space}

namespace SheetPresentation

theorem restrict_target (a : Cover Γ A n K p I) :
    ∃ (U : LocRingSpC) (φ : U ⟶ P) (q : A.carrierSpace ⟶ U),
      LocallyRingedSpace.IsOpenImmersion φ.val ∧ I ⊆ range φ.val.base ∧ q ≫ φ = p ∧
      large U n ⊆ range q.val.base ∧ Cover Γ A n K q (φ.val.base ⁻¹' I) := by
  let U : Opens P.space := ⟨range p.val.base ∪ (large P n)ᶜ,
    a.sheets.isOpenMap.isOpen_range.union (large_closed a.target a.reduced n).isOpen_compl⟩
  let j := inclusion P U
  have w : I ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    intro y hy
    by_cases b : y ∈ large P n
    · exact Or.inl (image_subset_range _ _ (a.hits ⟨hy,b⟩))
    exact Or.inr b
  have v : range p.val.base ⊆ range j.val.base :=
    subset_union_left.trans (OpenLift.incl_range P U).ge
  let q := OpenLift.factor j p v
  have e : q ≫ j = p := OpenLift.factor_comp j p v
  refine ⟨_,j,q,inferInstance,w,e,?_,a.target_open w e⟩
  rw [← large_preimage j]
  intro y hy
  obtain ⟨x,hx⟩ := show j.val.base y ∈ range p.val.base from y.property.resolve_right (not_not.mpr hy)
  exact ⟨x,(embedding j).injective ((map_comp _ _ e x).trans hx)⟩

theorem restrict_ambient (u : Cover Γ A n K p I)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (v : K ⊆ range i.val.base) :
    ∃ f : (A.pull i).carrierSpace ⟶ A.carrierSpace,
      LocallyRingedSpace.IsOpenImmersion f.val ∧ f ≫ A.embed = (A.pull i).embed ≫ i ∧
      Cover (Γ.carry i) (A.pull i) n (i.val.base ⁻¹' K) (f ≫ p) I := by
  obtain ⟨f,hf,e⟩ := carrier_open A i
  refine ⟨f,hf,e,u.size.pull i,compact_preimage_open i v u.compact,
    Comparisons.Generated.chart u.generated i,Comparisons.Keeps.pull u.keeps u.generated (.chart i),
    u.target,u.reduced,u.sheets.restrict f,u.synced.chart f e,u.subsetCompact,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := u.hits hy
    obtain ⟨z,hz⟩ := v hx
    have w : z ∈ (A.pull i).ideal.support := by
      rw [A.support_pull,mem_preimage,hz]
      exact A.embed_range.le ⟨x,rfl⟩
    obtain ⟨t,ht⟩ := (A.pull i).embed_range.ge w
    have l : f.val.base t = x :=
      A.embed_inj ((map_comp _ _ e t).trans ((congrArg i.val.base ht).trans hz))
    exact ⟨t,by rw [mem_preimage,mem_preimage,ht,hz]; exact hx,congrArg p.val.base l⟩

end SheetPresentation

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
