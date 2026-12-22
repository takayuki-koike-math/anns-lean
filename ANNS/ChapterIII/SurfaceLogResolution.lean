module

public import ANNS.ChapterIII.SurfaceLogRestrict

/-! # ANNS III.2.71–72. Log resolution of arbitrary coherent ideals on complex surfaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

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
open ANNS.ChapterIII.Coherence IdentityGluing
open Curve
attribute [local instance] Square.immersion
variable {K : Set R.space} {U V : Opens R.space}

/-- Theorem III.2.71 in dimension two. Only the points of the support
lying in the given compact set are required to have ambient dimension two. -/
theorem surface_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K)
    (hd : ∀ z ∈ K ∩ I.support, ModeledAt R z 2) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          HasSNC (toWeil a.smooth D) := by
  obtain ⟨U,hu,T,π,a⟩ := surface_neighbourhood h hi hn hc hd
  exact ⟨U,hu,T,π,a,a.formula_168⟩

/-- Global result when the support is compact. A locally finitely
generated ideal with dense complement of its support suffices. -/
theorem compact_surface (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hn : Dense I.supportᶜ) (hc : IsCompact I.support)
    (hd : ∀ z ∈ I.support, ModeledAt R z 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution I π := by
  have hb := hc.of_isClosed_subset (bad_closed hi) (bad_support I)
  obtain ⟨T,π,n,p⟩ := principalize h hi hn hb (fun z hz => hd z (bad_support I hz))
  obtain ⟨S,ρ,m,a⟩ := log_along h hi hn hc (fun z hz => hd z hz.1) p
  refine ⟨S,ρ ≫ π,a.smooth,⟨n+m,a.steps⟩,a.proper,a.invertible,?_⟩
  have t := support_of_invertible a.smooth a.invertible
  rw [extend_support] at t
  exact simple_of_points t (fun z hz => (a.good z ⟨hz,hz⟩).2)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
