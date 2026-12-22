module

public import ANNS.ChapterIII.SeparateFiniteSingular

/-! # ANNS III.2.71–72. Using local towers and local log resolutions at isolated singularities -/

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

variable {x : R.space} [LocallyRingedSpace.IsOpenImmersion i.val]

theorem singular_finite_at (e : range i.val.base ∩ singular R = {x}) :
    (singular T).Finite := by
  rw [← SingularLocus.preimage_open i]
  exact ((finite_singleton x).preimage (embedding i).injective.injOn).subset
    (fun y hy => e.le ⟨⟨y,rfl⟩,hy⟩)

theorem ResolvesAt.of_tower (e : range i.val.base ∩ singular R = {x})
    (k : IsComplexManifold S) (t : Tower ρ (singular T))
    (s : snc → Simple S (ρ.val.base ⁻¹' singular T)) :
    ResolvesAt R x snc := by
  obtain ⟨n,u⟩ := t.compact (singular_finite_at e).isCompact
  exact ⟨T,i,inferInstance,e,S,ρ,n,k,u,s⟩

theorem ResolvesAt.of_log (e : range i.val.base ∩ singular R = {x})
    (h : IsComplexSpace R) (a : LogResolution (singularIdeal T) ρ) :
    ResolvesAt R x True := by
  obtain ⟨n,t⟩ := a.steps
  have s := a.principal.normal
  rw [singular_support (space_out i h)] at t s
  exact ⟨T,i,inferInstance,e,S,ρ,n,a.smooth,t,fun _ => s⟩

theorem isolated_towers (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R))
    (a : ∀ x ∈ singular R, ∃ (T : LocRingSpC) (j : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion j.val ∧ range j.val.base ∩ singular R = {x} ∧
      ∃ (S : LocRingSpC) (ρ : S ⟶ T), IsComplexManifold S ∧
        Nonempty (Tower ρ (singular T)) ∧ Simple S (ρ.val.base ⁻¹' singular T)) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple T (π.val.base ⁻¹' singular R) := by
  apply isolated_2_72 h hr hc
  intro x hx
  obtain ⟨T,j,hj,e,S,ρ,k,⟨t⟩,s⟩ := a x hx
  exact ResolvesAt.of_tower e k t (fun _ => s)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
