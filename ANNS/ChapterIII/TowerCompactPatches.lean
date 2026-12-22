module

public import ANNS.ChapterIII.TowerClopenResolution
public import ANNS.ChapterIII.TowerIsolatedResolution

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

/-- Over a compact singular locus, principalize the pullback of the singular
ideal on a smooth model. The starting tower need not have normal crossings. -/
theorem refine (p : PrincipalizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact (singular R)) {f : T ⟶ R} (k : IsComplexManifold T)
    (s : Tower f (singular R)) : Parallel.Resolvable R := by
  have he : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  obtain ⟨G,φ,a⟩ := from_local_tower p (𝟙 R) h hr (fun x _ => ⟨x,rfl⟩) hc s k
  obtain ⟨n,g,t,_,_,e⟩ := compact_conclusion h a
  exact Parallel.of_finite (Monomial.Separation.of_steps h hr g t le_rfl e).finite

/-- Resolve each open chart over its own compact singular locus, then pass
to the whole space. Neither a bound on lengths nor an initial SNC
condition is required. -/
theorem compact_charts (p : PrincipalizationInput) (h : IsComplexSpace R) (hr : Reduced R)
    (g : ∀ x ∈ singular R, ∃ U : Opens R.space, x ∈ U ∧
      IsCompact (singular R ∩ (U : Set R.space)) ∧
      ∃ (G : LocRingSpC) (π : G ⟶ R.restrict U), IsComplexManifold G ∧
        Nonempty (Tower π (singular (R.restrict U)))) : Parallel.Resolved R := by
  have := h.hausdorff
  apply clopen_charts h hr
  intro x hx
  obtain ⟨U,hU,hc,G,π,k,⟨t⟩⟩ := g x hx
  let j := R.inclusion U
  have hsub : singular R ∩ (U : Set R.space) ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    exact inter_subset_right
  have hc' : IsCompact (singular (R.restrict U)) := by
    have hh := compact_preimage_open j hsub hc
    rw [preimage_inter,SingularLocus.preimage_open j] at hh
    have hu : j.val.base ⁻¹' (U : Set R.space) = univ :=
      eq_univ_of_forall (fun y => y.property)
    rwa [hu,inter_univ] at hh
  exact ⟨U,hU,hc.isClosed,refine p (space_out j h)
    (ReducedFunctions.reduced_open j hr) hc' k t⟩

end Neighbourhoods

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
