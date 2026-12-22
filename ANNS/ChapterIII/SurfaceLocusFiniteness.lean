module

public import ANNS.ChapterIII.SurfaceLocusImage

/-! # ANNS III.2.71–72. Local finiteness of the nonprincipal locus and the effect of modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates Cartier Cartier.Pullback LocalEquation
open QuotientCoherence (germAt)
open IsLocalRing PointBlowup PointPrincipal
open scoped ENat
open ANNS.ChapterIII.Coherence
variable {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    {n m k : ℕ} {I : DefiningIdeal R} {x : R.space} {W : Set R.space}
    {U V : Opens R.space} {Q : Ideal A} {J : Ideal B}
variable {π : T ⟶ R} {ρ : S ⟶ T} {y : T.space}

theorem bad_finite (h : IsComplexSpace R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact W) (hb : ∀ x ∈ W ∩ bad I, ∃ n, Bound (I.atPoint x) n) :
    (W ∩ bad I).Finite := by
  apply finite_along (bad_closed hi) hc
  intro z hz
  obtain ⟨n,a⟩ := hb z hz
  exact isolate_of_eventually hz.2 (Bound.near h (I.finite_iff.mp hi z) a)

theorem bad_image (π : T ⟶ R) :
    bad (extendIdeal π I) ⊆ π.val.base ⁻¹' bad I :=
  fun y hy h => hy (principal_extended π y h)

theorem bad_proper (a : Over π W) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact (bad I)) : IsCompact (bad (extendIdeal π I)) :=
  (a.proper.isCompact_preimage hc).of_isClosed_subset
    (bad_closed (extend_finite π hi)) (bad_image π)

theorem Bound.away (a : Over π W) (hy : π.val.base y ∉ W)
    (hb : Bound (I.atPoint (π.val.base y)) n) :
    Bound ((extendIdeal π I).atPoint y) n := by
  rw [extended_stalk]
  exact hb.map _ (a.away.stalk hy).2

/-- Manifold dimensions agree on the isomorphism locus and hence everywhere. -/
theorem dimension (a : Over π W) (h : IsComplexManifold R) (g : IsComplexManifold T)
    (z : T.space) : g.chart.dimension z = h.chart.dimension (π.val.base z) := by
  obtain ⟨w,hw,hw₁,hw₂⟩ := a.dense.inter_nhds_nonempty
    ((g.chart.dimension_locallyConstant.eventually_eq z).and
      ((π.val.base.hom.continuous.continuousAt (x := z)).eventually
        (h.chart.dimension_locallyConstant.eventually_eq (π.val.base z))))
  rw [← hw₁,← hw₂]
  obtain ⟨L,i,hi,he,hc⟩ := a.away
  obtain ⟨p,rfl⟩ := he.ge hw
  exact (ModeledAt.of_open i (g.chart.at_dimension (i.val.base p))).unique
    (ModeledAt.of_open (i ≫ π) (h.chart.at_dimension ((i ≫ π).val.base p)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
