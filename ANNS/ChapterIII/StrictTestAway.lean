module

public import ANNS.ChapterIII.StrictTestReduced

/-! # ANNS III.2.71–72. Recovering an isomorphism off the centre from the universal property -/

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

/-- It is enough to test the universal property over the exterior
on complex spaces. -/
theorem away_of_lift (h : IsComplexSpace R) (k : IsComplexSpace T)
    (hw : AnalyticSubset R W)
    (a : ∀ {S : LocRingSpC} (b : S ⟶ R), IsComplexSpace S →
      range b.val.base ⊆ Wᶜ → ∃! u : S ⟶ T, u ≫ π = b) :
    Away π W := by
  let i := inclusion R (outside hw)
  let j := inclusion T (Modification.above π hw)
  have hi := OpenLift.mono i
  have hj := OpenLift.mono j
  have ht : range (j ≫ π).val.base ⊆ Wᶜ := by
    rintro _ ⟨z,rfl⟩
    exact z.property
  obtain ⟨g,hg,_⟩ := a i (space_out i h) (by rw [OpenLift.incl_range]; exact subset_rfl)
  have he : range g.val.base ⊆ range j.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨z,rfl⟩
    change π.val.base (g.val.base z) ∉ W
    rw [map_comp _ _ hg z]
    exact z.property
  have he' : range (j ≫ π).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]; exact ht
  let v := OpenLift.factor j g he
  let u := OpenLift.factor i (j ≫ π) he'
  have hv : v ≫ j = g := OpenLift.factor_comp j g he
  have hu : u ≫ i = j ≫ π := OpenLift.factor_comp i _ he'
  have e : u ≫ g = j := by
    apply (a _ (space_out j k) ht).unique
    · rw [Category.assoc,hg,hu]
    · rfl
  let d : T.restrict (Modification.above π hw) ≅ R.restrict (outside hw) :=
    ⟨u,v,(cancel_mono j).mp (by rw [Category.assoc,hv,e,Category.id_comp]),
      (cancel_mono i).mp (by rw [Category.assoc,hu,← Category.assoc,hv,hg,Category.id_comp])⟩
  have := iso_open d
  refine ⟨_,j,OpenLift.incl_open _ _,OpenLift.incl_range _ _,?_⟩
  rw [← hu]
  exact comp_open d.hom i

theorem outside_lift (a : BlowsUp I π) (b : S ⟶ R) (h : IsComplexSpace S)
    (hb : range b.val.base ⊆ I.supportᶜ) : ∃! u : S ⟶ T, u ≫ π = b := by
  apply a.universal b h
  have e : (extendIdeal b I).support = ∅ := by
    rw [extend_support]
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz => hb ⟨z,rfl⟩ hz
  rw [unit_of_empty e]
  exact unit_invertible _

theorem away_of_blowup (a : BlowsUp I π) (hw : AnalyticSubset R I.support) :
    Away π I.support :=
  away_of_lift a.target a.source hw (fun b => outside_lift a b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
