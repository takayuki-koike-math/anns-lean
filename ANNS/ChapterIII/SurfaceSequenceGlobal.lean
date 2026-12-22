module

public import ANNS.ChapterIII.SurfaceSequenceFactorial

/-! # ANNS III.2.71–72. Global principalization when the nonprincipal locus is compact -/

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
attribute [local instance] OpenLift.incl_open
open IdentityGluing
variable {K : Set R.space}

theorem compact_sequence (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hc : IsCompact (bad I)) (hd : ∀ x ∈ bad I, ModeledAt R x 2) :
    (bad I).Finite ∧ ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), PointSequence I π m := by
  obtain ⟨n,a⟩ := uniform h hi hc hd (fun z hz => surface_bound h (hd z hz) _)
  exact ⟨a.finite,a.sequence⟩

theorem PointSequence.invertible (a : PointSequence I π n)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ) :
    Modules.Invertible (extendIdeal π I).asModule := by
  apply invertible_of_principal_stalks a.smooth (extend_finite _ hi) _ a.principal
  rw [extend_support]
  exact ((a.steps (bad_support I)).over (analytic_support I hi) hd).dense

/-- This records the principalization part of (168). The support of the
resulting divisor may still require an embedded resolution. -/
structure Principalization (I : DefiningIdeal R) (π : T ⟶ R) (n : ℕ) : Prop where
  seq : PointSequence I π n
  modification : Over π (bad I)
  invertible : Modules.Invertible (extendIdeal π I).asModule

theorem Principalization.cartier (a : Principalization I π n) :
    ∃! D : Cartier.Divisor T, ∃ hD : Effective D, extendIdeal π I = Twist.ideal hD :=
  invertible_iff_cartier.mp a.invertible

theorem principalize (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hn : Dense I.supportᶜ) (hc : IsCompact (bad I))
    (hd : ∀ x ∈ bad I, ModeledAt R x 2) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (m : ℕ), Principalization I π m := by
  obtain ⟨hf,T,π,m,a⟩ := compact_sequence h hi hc hd
  exact ⟨T,π,m,a,(a.steps subset_rfl).over (finite_analytic (example_2_31_i h) hf)
    (hn.mono (compl_subset_compl.mpr (bad_support I))),a.invertible hi hn⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
