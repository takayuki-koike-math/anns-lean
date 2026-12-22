module

public import ANNS.ChapterIII.SeparateFiniteIsolated

/-! # ANNS III.2.71–72. Local resolution of each isolated singularity suffices -/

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

/-- Smoothness of the source is required, and simple normal crossings can
be requested in addition. -/
def ResolvesAt (R : LocRingSpC) (x : R.space) (snc : Prop) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    range i.val.base ∩ singular R = {x} ∧
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (n : ℕ), IsComplexManifold S ∧
      Steps ρ (singular T) n ∧ (snc → Simple S (ρ.val.base ⁻¹' singular T))

theorem ResolvesAt.to_point {x : R.space} (a : ResolvesAt R x snc)
    (h : IsComplexSpace R) : AtPoint (singularIdeal R) x snc False := by
  obtain ⟨T,i,hi,e,S,ρ,n,k,t,s⟩ := a
  refine ⟨T,i,hi,by rwa [singular_support h],n,?_⟩
  rw [singular_ideal_pull]
  refine ⟨S,ρ,?_,k,?_,fun b => False.elim b⟩
  · rwa [singular_support (space_out i h)]
  rwa [singular_support (space_out i h)]

theorem resolve_singular_finite (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) (a : ∀ x ∈ singular R, ResolvesAt R x snc) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      (snc → Simple T (π.val.base ⁻¹' singular R)) := by
  rw [← singular_support h] at hf a
  obtain ⟨n,T,π,t,k,s,_⟩ := solve_isolated (Base.singular h hr) hf
    (fun x hx => (a x hx).to_point h)
  rw [singular_support h] at t s
  have m := t.over (theorem_2_52 h).2.1 (dense_outside h hr)
  exact ⟨T,π,n,k,t,m,iso_regular m,s⟩

theorem isolated_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R))
    (a : ∀ x ∈ singular R, ResolvesAt R x True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple T (π.val.base ⁻¹' singular R) := by
  have hd : _root_.IsDiscrete (singular R) := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨T,i,hi,e,_⟩ := a x hx
    exact ⟨_,(embedding i).isOpen_range,e⟩
  obtain ⟨T,π,n,k,t,m,g,s⟩ := resolve_singular_finite h hr (hc.finite hd) a
  exact ⟨T,π,n,k,t,m,g,s trivial⟩

theorem isolated_log (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite)
    (a : ∀ x ∈ singular R, ∃ (T : LocRingSpC) (i : T ⟶ R),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ range i.val.base ∩ singular R = {x} ∧
      ∃ (S : LocRingSpC) (ρ : S ⟶ T), LogResolution (singularIdeal T) ρ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π := by
  apply log_isolated (Base.singular h hr) (by rwa [singular_support h])
  rw [singular_support h]
  intro x hx
  obtain ⟨T,i,hi,e,b⟩ := a x hx
  exact ⟨T,i,hi,e,by rwa [singular_ideal_pull]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
