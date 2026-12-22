module

public import ANNS.ChapterIII.SeparateGermOpen

/-! # ANNS III.2.71–72. A local criterion at the points of a finite nonunit locus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction
variable {x : R.space} {K : Set R.space}

theorem Solved.near (h : Solved I n snc inv) (x : R.space) : NearPoint I x snc inv := by
  have u : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  obtain ⟨m,_,b⟩ := h.pull (𝟙 R)
  exact ⟨R,𝟙 R,u,⟨x,rfl⟩,m,b⟩

theorem finite_iff (a : Base I) (hf : I.support.Finite) :
    (∃ n, Solved I n snc inv) ↔ ∀ x ∈ I.support, NearPoint I x snc inv := by
  constructor
  · rintro ⟨n,h⟩ x _
    exact h.near x
  intro h
  let := a.space.hausdorff
  apply solve_isolated a hf
  intro x hx
  exact (h x hx).isolate (isDiscrete_iff_forall_mem_exists_isOpen.mp hf.isDiscrete x hx)

theorem finite_log_iff (a : Base I) (hf : I.support.Finite) :
    (∃ (T : LocRingSpC) (φ : T ⟶ R), LogResolution I φ) ↔
    ∀ x ∈ I.support, ∃ (L : LocRingSpC) (b : L ⟶ R),
      LocallyRingedSpace.IsOpenImmersion b.val ∧ x ∈ range b.val.base ∧
        ∃ (S : LocRingSpC) (σ : S ⟶ L), LogResolution (extendIdeal b I) σ := by
  constructor
  · rintro ⟨T,φ,k⟩ x _
    obtain ⟨n,p⟩ := Solved.of_log k
    obtain ⟨L,b,hb,hx,_,w⟩ := p.near x
    obtain ⟨S,σ,_,d⟩ := Solved.log (a.pull b) w
    exact ⟨L,b,hb,hx,S,σ,d⟩
  intro h
  have t : ∀ x ∈ I.support, NearPoint I x True True := by
    intro x hx
    obtain ⟨L,b,hb,hx',S,σ,k⟩ := h x hx
    exact ⟨L,b,hb,hx',Solved.of_log k⟩
  obtain ⟨_,k⟩ := (finite_iff a hf).mpr t
  obtain ⟨T,φ,_,s⟩ := Solved.log a k
  exact ⟨T,φ,s⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
