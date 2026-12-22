module

public import ANNS.ChapterIII.StrictTestAway

/-! # ANNS III.2.71–72. A proper universal blow-up of a reduced space is a modification -/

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

theorem over_of_blowup (a : BlowsUp I π) (h : Reduced R) (k : Reduced T)
    (hw : AnalyticSubset R I.support) (hd : Dense I.supportᶜ)
    (hp : IsProperMap π.val.base) : Over π I.support := by
  refine ⟨a.source,a.target,k,h,hp,?_,hw,?_,away_of_blowup a hw⟩
  · let i := inclusion R (outside hw)
    obtain ⟨g,hg,_⟩ := outside_lift a i (space_out i a.target)
      (by rw [OpenLift.incl_range]; exact subset_rfl)
    have incl : I.supportᶜ ⊆ range π.val.base := by
      intro z hz
      let p : (R.restrict (outside hw)).space := ⟨z,hz⟩
      exact ⟨g.val.base p,map_comp _ _ hg p⟩
    exact fun z => closure_minimal incl hp.isClosed_range (hd z)
  have ht := dense a.source a.invertible
  rw [extend_support] at ht
  exact ht

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup
