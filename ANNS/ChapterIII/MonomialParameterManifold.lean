module

public import ANNS.ChapterIII.MonomialParameterZero

/-! # ANNS III.2.71–72. Prescribing germs on the original complex manifold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}
open SurfaceDescent SurfaceDescent.Curve
variable {t : Fin (n+1) → LocalRing M.object p}

theorem manifold_coordinates (h : IsComplexManifold R)
    (d : ModeledAt R x (n+1)) (s : Fin (n+1) → LocalRing R x)
    (e : maximalIdeal (LocalRing R x) = Ideal.span (range s)) :
    ∃ c : Center h.chart.atlas x n,
      ∀ (W : Set R.space) {k : ℕ} (l : Fin k → Fin (n+1)), AnalyticSubset R W →
        (vanishing R W).atPoint x = Ideal.span (range (s ∘ l)) →
        ∀ᶠ z in 𝓝 x, z ∈ W ↔ ∀ j, c.e z (l j) = 0 := by
  let i := h.chart.identification.hom
  have hi : LocallyRingedSpace.IsOpenImmersion i.val := iso_open h.chart.identification
  let f : LocalRing R x →+* LocalRing h.chart.atlas.object x := sharp i x
  have t : maximalIdeal (LocalRing h.chart.atlas.object x) = Ideal.span (range (f ∘ s)) := by
    rw [Set.range_comp,← Ideal.map_span,← e]
    exact (map_maximalIdeal_of_surjective f (openStalk i x).surjective).symm
  obtain ⟨c,u⟩ := choose_coordinates (origin h (h.chart.dimension_iff.mpr d)) t
  refine ⟨c,fun W k l hw v => ?_⟩
  apply coordinate_intersection (atlas_space h) c l (analytic_preimage hw i)
  have a : coordinate c = f ∘ s := funext u
  rw [a,← IdentityGluing.vanishing_pull,extended_stalk]
  change Ideal.map f ((vanishing R W).atPoint x) = _
  rw [v,Ideal.map_span,← Set.range_comp]
  rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters
