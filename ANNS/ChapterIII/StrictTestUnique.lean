module

public import ANNS.ChapterIII.StrictTestSeparate

/-! # ANNS III.2.71–72. Uniqueness of lifts for every modification -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup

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
open QuotientCoherence (germAt germAt_res local_relations)
open scoped nonZeroDivisors
variable {U V : Opens R.space} {f g : T ⟶ R} {J : DefiningIdeal T}

theorem lift_off (a : Over π W) (b : S ⟶ R) (hb : range b.val.base ⊆ Wᶜ) :
    ∃! u : S ⟶ T, u ≫ π = b := by
  let j := inclusion R (outside a.analytic)
  have hr : range b.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range]; exact hb
  obtain ⟨B⟩ := off_square a
  have e : B.lift ≫ π = j := B.on_id
  let v := OpenLift.factor j b hr
  have hv : v ≫ j = b := OpenLift.factor_comp j b hr
  refine ⟨v ≫ B.lift,by change (v ≫ B.lift) ≫ π = b; rw [Category.assoc,e,hv],?_⟩
  intro u hu
  obtain ⟨l,rfl⟩ := B.factor u (by rw [hu]; exact hr)
  have := OpenLift.mono j
  rw [Category.assoc,e] at hu
  rw [(cancel_mono j).mp (hu.trans hv.symm)]

/-- Uniqueness of lifts through a modification follows automatically
from invertibility on the test space, even with nilpotents. -/
theorem unique (a : Over π I.support) (b : S ⟶ R) (h : IsComplexSpace S)
    (hi : Modules.Invertible (extendIdeal b I).asModule)
    {u v : S ⟶ T} (hu : u ≫ π = b) (hv : v ≫ π = b) : u = v := by
  let D := Modification.above b a.analytic
  let j := inclusion S D
  have hr : (extendIdeal b I).supportᶜ ⊆ range j.val.base := by
    rw [OpenLift.incl_range,extend_support]
    exact subset_rfl
  apply separated a.source h hi j hr
  apply (lift_off a (j ≫ b) (by rintro _ ⟨z,rfl⟩; exact z.property)).unique
  · rw [Category.assoc,hu]
  · rw [Category.assoc,hv]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
