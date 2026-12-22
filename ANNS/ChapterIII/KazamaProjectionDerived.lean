module

public import ANNS.ChapterIII.KazamaCurveTopology
public import ANNS.ChapterIII.KazamaInverseRing

/-! # ANNS III.2.198. Comparing pullback along the projection with the annular calculation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
variable {P Q : Opens (Curve A)}
attribute [local instance] sheafModule
attribute [local instance] curveScalar
variable (hu : ‖u‖ = 1) {W L : Opens (Total A hu)}
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterIII.Kazama.InverseImage
set_option maxRecDepth 6500

abbrev baseMap := (projectionMorphism A hu).val.base

theorem left_pre (U : Opens ℂ) :
    firstRegion A hu U ≤ BaseMap.pre (baseMap A hu) (leftOpen A) :=
  fun _ h => projection_left A hu U h

theorem right_pre (U : Opens ℂ) :
    secondRegion A hu U ≤ BaseMap.pre (baseMap A hu) (rightOpen A) :=
  fun _ h => projection_right A hu U h

def pullDerived (U : Opens ℂ) (n : ℕ) : curveH A n →+ sheafH A hu U n :=
  InverseImage.derived (X:=curveSpace A) (Y:=base A hu) (curveModule A) (ringModule A hu)
    (baseMap A hu) (sup_pre (baseMap A hu) (left_pre A hu U) (right_pre A hu U))
    (InverseImage.coefficient (projectionMorphism A hu)) n

theorem pullDerived_connect (U : Opens ℂ) (s : B A (bothOpen A)) :
    pullDerived A hu U 1 (connect A s) = connecting A hu U (pullOverlap A hu U s) :=
  derived_obstruction (X:=curveSpace A) (Y:=base A hu) (curveModule A) (ringModule A hu)
    (baseMap A hu) (left_pre A hu U) (right_pre A hu U) (InverseImage.coefficient (projectionMorphism A hu)) s

theorem pullDerived_one (U : Opens ℂ) (x : curveH A 1) :
    pullDerived A hu U 1 x = onClasses A hu U x := by
  obtain ⟨s,rfl⟩ := connect_onto A x
  exact (pullDerived_connect A hu U s).trans (onClasses_connect A hu U s).symm

theorem pullDerived_iso (d : Bound u) (x : curveH A 1) :
    let _ := curveTopology A
    let _ := oneTopology A hu circular_star
    classesEquiv A hu d x = pullDerived A hu starPlane 1 x :=
  (classesEquiv_apply A hu d x).trans (pullDerived_one A hu starPlane x).symm

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
