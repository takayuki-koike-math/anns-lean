module

public import ANNS.ChapterIII.NegativeSquare
public import ANNS.ChapterIII.ProjectiveSigns

/-! # ANNS III.2.25. The holomorphic identification of the tangent bundle with O(2) -/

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

abbrev TangentIndex := HolBundle.Line.ChangeIndex (X := Line) (A := standard 1) tangent W
abbrev DualIndex := HolBundle.Line.ChangeIndex (X := Line) (A := standard 1) hyperplane W

def tangentIndex : TangentIndex where
  index := axis
  le i x hx := by
    change x ∈ ((pureStd 1).coord (axis i)).source
    rw [axis_chart]
    exact hx.1

def dualIndex : DualIndex where
  index := pivot
  le _ _ hx := hx.1

theorem tangent_entry (x : Space 1) (hz : x ∈ small 1) (hw : x ∈ small 0) :
    (tangent.data.transition (axis 1) (axis 0) x).val 0 0 = -(coord 1 x)^2 := by
  have hs := Presentation.Metric.native_coeff (L := tangent.data) (axis 1) (axis 0)
    (x := x) (tangentIndex.le 1 hz) (tangentIndex.le 0 hw)
  exact hs.symm.trans (tangent_change (by decide : (1:Fin 2) ≠ 0) hz.1 hw.1)

theorem tangent_square :
    bundleClass tangent = bundleClass hyperplane + bundleClass hyperplane := by
  refine HolBundle.Line.negative_square (X := Line) tangent hyperplane
    tangentIndex dualIndex total_W ?_
  intro x hz hw
  exact (tangent_entry x hz hw).trans (congrArg (fun a : ℂ ↦ -a^2)
    (dual_change (x := x) hz.1 hw.1).symm)

theorem tangent_twist :
    HolBundle.Isomorphic tangent (Tautological.twist (basis 1) 2) := by
  apply (HolBundle.Line.eq_iff _ _).mp
  rw [HolBundle.Line.square_pic (X := Line) tangent hyperplane tangent_square,
    Tautological.twist_class]
  change HolBundle.Line.cl (HolBundle.Line.dual taut) +
    HolBundle.Line.cl (HolBundle.Line.dual taut) = -(2:ℤ) • HolBundle.Line.cl taut
  rw [HolBundle.Line.dual_class,neg_smul,show (2:ℤ) = 1 + 1 by decide,add_smul,one_smul]
  abel

def tangent_twist_sheaf : tangent.sheaf ≅ Tautological.O (basis 1) 2 :=
  Classical.choice ((HolBundle.isomorphic_iff _ _).mp tangent_twist)


end LineDegree

end ANNS.ChapterIII.ComplexGeometry
