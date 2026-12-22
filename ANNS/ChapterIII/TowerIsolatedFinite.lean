module

public import ANNS.ChapterIII.TowerCompactPatches
public import ANNS.ChapterIII.SeparateGermResolution

/-! # ANNS III.2.72. Extending locally finite towers by the identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Neighbourhoods
open Separated

/-- It suffices, at each isolated singularity, to produce some finite
sequence with smooth source. No common length and no SNC input are needed. -/
theorem isolated_finite_iff (p : PrincipalizationInput) (h : IsComplexSpace R)
    (hr : Reduced R) (hd : _root_.IsDiscrete (singular R)) :
    Parallel.Resolved R ↔ ∀ x ∈ singular R, NearPoint (singularIdeal R) x False False := by
  constructor
  · rintro ⟨T,π,k,_,_,_,t,_⟩ x _
    exact tower_near_point h k t (fun a => a.elim) x
  intro f
  apply compact_charts p h hr
  intro x hx
  have e := singular_support h
  have d : _root_.IsDiscrete (singularIdeal R).support := by rwa [e]
  have iso : PointPrincipal.IsolatedAlong (R := R) (singularIdeal R).support {x} :=
    fun y hy => isDiscrete_iff_forall_mem_exists_isOpen.mp d y hy.2
  obtain ⟨U,hU,eq,n,T,π,t,k,_⟩ :=
    solve_near (inv := False) (snc := False) (Base.singular h hr)
      isCompact_singleton iso (fun y hy => f y (e.le hy.2))
  rw [e] at eq
  rw [Resolution.restrict,singular_ideal_pull,
    singular_support (space_out (R.inclusion U) h)] at t
  obtain ⟨u,_⟩ := Prefix.of_steps t
  refine ⟨U,hU rfl,?_,T,π,k,⟨u⟩⟩
  rw [inter_comm,eq]
  exact (finite_singleton x).inter_of_left _ |>.isCompact

theorem isolated_tower_iff (p : PrincipalizationInput) (h : IsComplexSpace R)
    (hr : Reduced R) (hd : _root_.IsDiscrete (singular R)) :
    Parallel.Resolved R ↔ ∀ x ∈ singular R, TowerNear R x False := by
  constructor
  · rintro ⟨T,π,k,_,_,_,t,_⟩ x _
    exact ⟨R,𝟙 R,iso_open (Iso.refl R),⟨x,rfl⟩,T,π,k,⟨t⟩,fun a => a.elim⟩
  intro a
  exact (isolated_finite_iff p h hr hd).mpr fun x hx => (a x hx).to_point h

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
