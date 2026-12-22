module

public import ANNS.ChapterIII.TowerCompactComponents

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
open OpenRestriction OpenRestriction.Levels

/-- A tower with smooth source near each specified compact set. -/
def SmoothNear (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    K ⊆ range i.val.base ∧ ∃ (S : LocRingSpC) (ρ : S ⟶ T) (n : ℕ),
      IsComplexManifold S ∧ Steps ρ (singular T) n

theorem smooth_near (h : IsComplexSpace R) (a : Parallel.Resolved R)
    {K : Set R.space} (hc : IsCompact K) : SmoothNear R K := by
  let := remark_2_30 h
  obtain ⟨B,hB,b,_⟩ := exists_compact_between hc isOpen_univ (subset_univ _)
  let U : Opens R.space := ⟨interior B,isOpen_interior⟩
  let j := R.inclusion U
  obtain ⟨T,π,k,_,_,_,t,_⟩ := a
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image j π
  have hs : range j.val.base ∩ singular R ⊆ B := by
    rw [OpenLift.incl_range]
    exact inter_subset_left.trans interior_subset
  obtain ⟨n,u⟩ := Levels.finite_on t D hB hs
  refine ⟨_,j,inferInstance,by rw [OpenLift.incl_range];exact b,S,ρ,n,manifold D.lift k,?_⟩
  rwa [SingularLocus.preimage_open] at u

/-- A finite sequence resolving a neighbourhood of a compact singular
component works over an open subchart with compact trace. -/
theorem smooth_trace (h : IsComplexSpace R) {x : R.space} (hx : x ∈ singular R)
    (hc : IsCompact (connectedComponentIn (singular R) x))
    (a : SmoothNear R (connectedComponentIn (singular R) x)) :
    ∃ U : Opens R.space, x ∈ U ∧ IsCompact (singular R ∩ (U : Set R.space)) ∧
      ∃ (G : LocRingSpC) (π : G ⟶ R.restrict U), IsComplexManifold G ∧
        Nonempty (Tower π (singular (R.restrict U))) := by
  have := h.hausdorff
  have := remark_2_30 h
  obtain ⟨T,i,hi,hs,S,ρ,_,k,t⟩ := a
  obtain ⟨O,ho,hu,hsub,hc'⟩ := compact_trace (singular_closed R) hx hc
    (embedding i).isOpen_range hs
  let U : Opens R.space := ⟨O,ho⟩
  obtain ⟨j,hj,_⟩ := sub_open (R.inclusion U) i (by rw [OpenLift.incl_range];exact hsub)
  obtain ⟨G,π,⟨D⟩⟩ := inverse_image j ρ
  obtain ⟨s,_⟩ := Prefix.of_steps t
  obtain ⟨u,_⟩ := pull_singular D s
  exact ⟨U,hu,hc',G,π,manifold D.lift k,⟨u⟩⟩

theorem component_iff (p : PrincipalizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (hc : ∀ x ∈ singular R, IsCompact (connectedComponentIn (singular R) x)) :
    Parallel.Resolved R ↔ ∀ x ∈ singular R, SmoothNear R (connectedComponentIn (singular R) x) :=
  ⟨fun a x hx => smooth_near h a (hc x hx),
    fun g => compact_charts p h hr fun x hx => smooth_trace h hx (hc x hx) (g x hx)⟩

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
