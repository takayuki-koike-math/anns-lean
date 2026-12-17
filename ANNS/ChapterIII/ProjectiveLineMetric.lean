module

public import ANNS.ChapterIII.ReciprocalTangent

/-! # ANNS III.2.23. A smooth metric on the tangent bundle including the point at infinity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas
open scoped LinearAlgebra.Projectivization

namespace ProjectiveMetric

open ProjectiveAtlas FubiniStudy HolBundle
open scoped ComplexConjugate ComplexOrder Matrix

theorem reciprocal_coeff {z w : H 1} (h : w 0 = (z 0)⁻¹) (hz : z 0 ≠ 0) :
    coefficient 1 scale w = ‖-(z 0)^2‖ ^ 2 * coefficient 1 scale z := by
  rw [fs_coeff,fs_coeff,h,norm_neg,norm_pow,norm_inv]
  have hn := norm_pos_iff.mpr hz
  rw [inv_pow,show 1 + (‖z 0‖ ^ 2)⁻¹ = (1 + ‖z 0‖ ^ 2) / ‖z 0‖ ^ 2 by field_simp; ring]
  rw [div_pow]
  field_simp

abbrev tangent := Tangent.bundle (pureStd 1)

def fsCover : Tangent.RadialCover (pureStd 1) (Fin 2) 1 scale where
  center := axis
  cover x := by
    obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis 1) x
    exact ⟨i,by rw [axis_chart]; exact hi⟩
  positive := scale_pos
  target _ z _ := radial_pos z
  change i j x hi hj := by
    by_cases h : i = j
    · subst j
      rw [← Tangent.curve_coeff _ hi hi,
        Presentation.Metric.self_coeff _ ((Tangent.curve_base _ _ _).mpr hi),norm_one,
        one_pow,one_mul]
    rw [axis_chart] at hi hj
    rw [axis_velocity h hi hj,axis_chart,axis_chart]
    exact reciprocal_coeff (overlap_coord h hi) (overlap_ne h hi hj)

def fs : tangent.data.Metric := fsCover.metric

theorem full_target (i : Fin 2) (z : H 1) :
    z ∈ ((pureStd 1).coord (fsCover.center i)).target := by
  change z ∈ ((pureStd 1).coord (axis i)).target
  rw [axis_chart]
  exact mem_univ _

theorem fs_value (i : Fin 2) (z : H 1) :
    fs.lengthSq (Tangent.curveDisplay (pureStd 1) (axis i)) ((patch i).symm z) =
      1 / (2 * Real.pi * (1 + ‖z 0‖ ^ 2)^2) := by
  have h := fsCover.in_coord i (full_target i z)
  change fs.lengthSq (Tangent.curveDisplay (pureStd 1) (axis i))
    (((pureStd 1).coord (axis i)).symm z) = _ at h
  rw [axis_chart,fs_coeff] at h
  exact h

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
