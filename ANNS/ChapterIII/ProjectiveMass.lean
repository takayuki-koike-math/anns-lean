module

public import ANNS.ChapterIII.ProjectiveArea

/-! # ANNS III.2.23. The fundamental form has area one and the normalized tangent curvature has integral two -/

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

open MeasureTheory

open Bidegree

theorem area_integrable (i : Fin 2) :
    Integrable (chartDensity (omega i)) ∧ Integrable (chartDensity (chern i)) := by
  have ho : Integrable (chartDensity (omega i)) := by rw [area_omega]; exact integrable_fs
  refine ⟨ho,?_⟩
  rw [show chartDensity (chern i) = (fun z ↦ 2 * chartDensity (omega i) z) from
    funext (area_chern i)]
  exact ho.const_mul 2

theorem area_one (i : Fin 2) : chartIntegral omega i = 1 := by
  rw [chartIntegral,area_omega,plane_fs]

theorem area_two (i : Fin 2) : chartIntegral chern i = 2 := by
  have he := area_one i
  rw [chartIntegral] at he ⊢
  simp_rw [area_chern]
  rw [integral_const_mul,he,mul_one]

theorem integral_fs : integral omega = 1 := area_one _

theorem integral_chern : integral chern = 2 := area_two _

/-- Example III.2.23(i), read in the z- and w-charts of the tangent bundle. -/
theorem example_2_23_i :
    (∀ (i : Fin 2) (z : H 1),
      fs.lengthSq (tangentChart i) ((patch i).symm z) =
        1 / (2 * Real.pi * (1 + ‖z 0‖ ^ 2)^2) ∧
      fsCover.curvatureAt i z = ((2 / (1 + ‖z 0‖ ^ 2)^2 : ℝ) : ℂ) • Bidegree.volume 1 ∧
      fsCover.curvatureAt i z = ((4 * Real.pi : ℝ) : ℂ) • omega i z) ∧
    Consistent omega ∧ Consistent chern ∧ integral omega = 1 ∧ integral chern = 2 :=
  ⟨fun i z ↦ ⟨fs_value i z,fs_curvature i z,ratio i z⟩,compatible_omega,compatible_chern,
    integral_fs,integral_chern⟩

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
