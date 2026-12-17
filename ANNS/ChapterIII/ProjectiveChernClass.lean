module

public import ANNS.ChapterIII.ProjectiveDegree
public import ANNS.ChapterIII.LogarithmCover
public import ANNS.ChapterIII.ProjectiveLineCurvature
public import ANNS.ChapterIII.ProjectiveTwist
public import ANNS.ChapterIII.TautologicalFrame
public import ANNS.ChapterIII.DualTransition

/-! # ANNS III.2.25. Integral Chern classes of holomorphic line bundles and the two native frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace LineDegree

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ContinuousAtlas ExponentialSequence
attribute [local instance] OrderedCech.has_ext

variable {ι κ τ : Type}

open ProjectiveMetric ProjectiveMetric.Annuli AnnularExponential ANNS.LineClass

open ProjectiveAtlas HolBundle
open scoped LinearAlgebra.Projectivization
set_option maxRecDepth 4096

abbrev BundleOnLine := HolBundle.Object (standard 1) 1

abbrev integralC1 (L : BundleOnLine) : H2 := Presentation.c1 (X := Line) L.data

structure LineFrames (L : BundleOnLine) where
  frame : Fin 2 → L.data.Display
  valid : ∀ i x, x ∈ small i → x ∈ (frame i).base

namespace LineFrames

variable {L : BundleOnLine} (d : LineFrames L)

def charts : PairFrames L.data.frameCocycle :=
  nativePair L.data.frameCocycle d.frame (fun i _ ↦ d.valid i _)

def map : WindMap := d.charts.transition

theorem value (z : Ann) :
    (d.map z : ℂ) = (d.frame 1).coefficient (d.frame 0) 0 0 (annulusMap z) := by
  have e : d.map z =
      (d.frame 1).transitionUnit (d.frame 0) (annulusMap z) :=
    PairFrames.from_native L.data.frameCocycle d.frame (fun i _ ↦ d.valid i _) z
  rw [e,Presentation.Display.unit_value _ _
    (d.valid _ _ (annulus_small 1 z)) (d.valid _ _ (annulus_small 0 z))]

theorem degree_c1 : degree (integralC1 L) = wind d.map := degree_frames d.charts

end LineFrames

abbrev taut : BundleOnLine := Tautological.bundle (basis 1)
abbrev hyperplane : BundleOnLine := HolBundle.Line.dual taut

def tautCharts : LineFrames taut where
  frame i := taut.data.display (affine (pivot i)) (standard_chart i)
    (taut.data.localFrame (pivot i))
  valid _ _ h := ⟨h.1,h.1⟩

def dualCharts : LineFrames hyperplane where
  frame i := hyperplane.data.display (affine (pivot i)) (standard_chart i)
    (hyperplane.data.localFrame (pivot i))
  valid _ _ h := ⟨h.1,h.1⟩

def tangentCharts : LineFrames tangent where
  frame := tangentChart
  valid i x h := (Tangent.curve_base _ _ _).mpr (by rw [axis_chart]; exact h.1)


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
