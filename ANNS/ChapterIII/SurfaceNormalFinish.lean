module

public import ANNS.ChapterIII.SurfaceNormalSeparate

/-! # ANNS III.2.71–72. Principalization after resolving the set of zeros -/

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
variable {K : Set R.space}

theorem PointSequence.at_all (a : PointSequence I π n) (hw : AnalyticSubset R W)
    (hs : ∀ z ∈ W, SimpleAt R W z) :
    ∀ y ∈ π.val.base ⁻¹' W, SimpleAt T (π.val.base ⁻¹' W) y := by
  induction a with
  | stop _ _ => exact hs
  | next h hp _ _ ih =>
    exact ih (analytic_preimage hw (blowdown h hp)) (blowdown_simple_at h hp hw hs)

/-- The set-theoretic resolution and the principalization need not have
the same centres. Only compactness of the original nonprincipal locus is used. -/
theorem finish (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (hc : IsCompact (bad I))
    (hm : ∀ z ∈ bad I, ModeledAt R z 2)
    (g : IsComplexManifold T) (t : Steps π I.support n)
    (hs : ∀ z ∈ π.val.base ⁻¹' I.support, SimpleAt T (π.val.base ⁻¹' I.support) z) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (m : ℕ), PointSequence (extendIdeal π I) ρ m ∧
      Steps (ρ ≫ π) I.support (n+m) ∧ LogResolution I (ρ ≫ π) := by
  have ha := analytic_support I hi
  have b := t.over ha hd
  have hb : ∀ z ∈ bad (extendIdeal π I), ModeledAt T z 2 :=
    fun z hz => modeled_over (y := z) b h g (hm _ (bad_image (I := I) π hz))
  have he : Dense (extendIdeal π I).supportᶜ := by rw [extend_support]; exact b.dense
  obtain ⟨S,ρ,m,c⟩ := principalize g (extend_finite _ hi) he (bad_proper b hi hc) hb
  have ht := c.seq.steps (bad_support _)
  rw [extend_support] at ht
  have st := t.comp ht
  have hin : Modules.Invertible (extendIdeal (ρ ≫ π) I).asModule := by
    rw [extend_comp]
    exact c.invertible
  have hH := support_of_invertible c.seq.smooth hin
  rw [extend_support] at hH
  exact ⟨S,ρ,m,c.seq,st,c.seq.smooth,⟨_,st⟩,st.over ha hd,hin,
    simple_of_points hH (c.seq.at_all (analytic_preimage ha π) hs)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
