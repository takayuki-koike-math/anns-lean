module

public import ANNS.ChapterIII.BlowupAdaptedDimension
public import ANNS.ChapterIII.SmoothContainment

/-! # ANNS III.2.71–72. Smoothness passes to any analytic subset of the same codimension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1720000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted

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

attribute [local instance] Form.immersion

theorem contained (h : IsComplexSpace R) (hz : AnalyticSubset R Z)
    {B : Set R.space} (hb : AnalyticSubset R B) (hs : B ⊆ Z)
    (hx : x ∈ B) (hd : Codimension.atPoint R B x = Codimension.atPoint R Z x)
    (hm : SmoothLocus.At R Z x m) : SmoothLocus.At R B x m := by
  let J := vanishing R B
  let q : J.base := ⟨x,(support_vanishing hb).ge hx⟩
  have hle : (vanishing R Z).atPoint x ≤ J.atPoint x :=
    vanishing_le (Eventually.of_forall fun _ hp => hs hp)
  have hdim : Codimension.inside R B x = Codimension.inside R Z x := by
    have h₁ := inside_le h hb hx
    have h₂ := inside_le h hz (hs hx)
    unfold Codimension.atPoint at hd
    omega
  refine ⟨q,rfl,(Jacobian.contained J q (J.finite_iff.mp (finite_vanishing h hb) x)
    hm ((vanishing R Z).finite_iff.mp (finite_vanishing h hz) x) hle).2 ?_⟩
  change Dimension.localDim (vanishing R B).object q = _
  rw [Dimension.closed_germ B q,← cast_inside h hb hx,hdim,cast_inside h hz (hs hx)]
  exact hm.dimension

theorem component (h : IsComplexManifold R) (hz : Smooth R Z)
    (hd : PureCodim R Z r) {B : Set R.space} (hb : B ∈ Components.components R Z) :
    Smooth R B := by
  have k := example_2_31_i h
  have hb' := Weil.component_codim k (Weil.constant_manifold h) hz.1 hd hb
  refine ⟨hb.1.1,fun p hp => ?_⟩
  obtain ⟨d,hm⟩ := hz.2 p (hb.1.2.2 hp)
  exact ⟨d,contained k hz.1 hb.1.1 hb.1.2.2 hp
    ((hb' p hp).trans (hd p (hb.1.2.2 hp)).symm) hm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Adapted
