module

public import ANNS.ChapterIII.BlowupGeneratorsLocal

/-! # ANNS III.2.71–72. Smooth centres of arbitrary codimension locally and over a single generating neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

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

open Coordinates ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

variable {Z : Set R.space}

theorem Admits.extend (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (hi : AnalyticSubset R I.support)
    (hs : I.support ⊆ range i.val.base) (a : Admits (extendIdeal i I)) :
    Admits I := by
  obtain ⟨L,q,hq,d⟩ := a
  rw [extend_support] at hq
  obtain ⟨G,π,m,⟨D⟩⟩ := extend_modification i h hr hi hs hq
  exact ⟨G,π,m,D.blowsUp m hs d⟩

theorem Admits.stage (a : Admits (vanishing R Z)) (hz : Smooth R Z) :
    ∃ (T : LocRingSpC) (π : T ⟶ R),
      Stage π Z ∧ Over π Z ∧ BlowsUp (vanishing R Z) π := by
  obtain ⟨T,π,b,d⟩ := a
  rw [support_vanishing hz.1] at b
  exact ⟨_,π,.universal b hz d,b,d⟩

theorem local_stage (h : IsComplexSpace R) (hr : Reduced R)
    (hz : Smooth R Z) (hd : Dense Zᶜ) (x : R.space) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U),
      Stage π ((inclusion R U).val.base ⁻¹' Z) ∧
      BlowsUp (vanishing (R.restrict U) ((inclusion R U).val.base ⁻¹' Z)) π := by
  obtain ⟨U,hx,T,π,a,d⟩ := local_center h hr Z hz.1 hd x
  exact ⟨U,hx,T,π,.universal a (OpenRestriction.smooth (b := inclusion R U) hz) d,d⟩

theorem supported (h : IsComplexSpace R) (hr : Reduced R)
    (hi : LocallyFinitelyGenerated I.asModule) (hd : Dense I.supportᶜ)
    (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (hs : I.support ⊆ range i.val.base) (hg : Generated (extendIdeal i I)) :
    Admits I := by
  apply Admits.extend i h hr (analytic_support I hi) hs
  apply hg.admits (space_out i h) (ReducedFunctions.reduced_open i hr)
  rw [extend_support]
  exact dense_open i hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
