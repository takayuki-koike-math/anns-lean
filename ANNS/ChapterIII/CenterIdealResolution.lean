module

public import ANNS.ChapterIII.CenterIdealTransform

/-! # ANNS III.2.71–72. One-stage log resolutions with smooth support of arbitrary dimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open PointPrincipal

variable {K : Set R.space}
open SurfaceDescent (bad bad_closed)

theorem log_of_principal (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (a : Stage π I.support) (hp : ∀ y, ((extendIdeal π I).atPoint y).IsPrincipal) :
    LogResolution I π := by
  have k := RegularCenter.manifold h a
  refine ⟨k,⟨1,.single a subset_rfl⟩,a.over,?_,RegularCenter.simple h a⟩
  exact invertible_of_principal_stalks k (extend_finite π hi)
    (by rw [extend_support]; exact a.over.dense) hp

theorem log (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (a : Stage π I.support)
    (ht : ∀ x ∈ I.support, ∃ m, Test I I.support x m) :
    LogResolution I π := by
  apply log_of_principal h hi a
  intro y
  by_cases hy : π.val.base y ∈ I.support
  · obtain ⟨_,b⟩ := ht _ hy
    exact principal h a b
  rw [DefiningIdeal.off_support _ (by rw [extend_support]; exact hy)]
  infer_instance

theorem resolve (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (hs : Smooth R I.support)
    (ht : ∀ x ∈ I.support, ∃ m, Test I I.support x m) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π I.support ∧ LogResolution I π := by
  obtain ⟨T,π,a,_⟩ := step h hs hd
  exact ⟨_,π,a,log h hi a ht⟩

theorem reduced (h : IsComplexManifold R) (hi : LocallyFinitelyGenerated I.asModule)
    (hd : Dense I.supportᶜ) (hs : Smooth R I.support) (hr : Reduced I.object) :
    ∃ (T : LocRingSpC) (π : T ⟶ R), Stage π I.support ∧ LogResolution I π := by
  have he := reduced_support (example_2_31_i h) hi hr
  apply resolve h hi hd hs
  intro x _
  exact ⟨1,Test.power (by rw [pow_one,← he])⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.RegularCenter
