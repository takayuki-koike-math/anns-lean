module

public import ANNS.ChapterIII.ProjectiveInfinity
public import ANNS.ChapterII.AnnulusBoundaryLift

/-! # ANNS III.2.25. Two disks on the projective line whose intersection is the annulus of Exercise II.2 -/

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

namespace Annuli

open AnnularExponential

def small (i : Fin 2) : Opens (Space 1) :=
  ⟨(patch i).source ∩ patch i ⁻¹' {w | ‖w 0‖ < 2},
    (patch i).isOpen_inter_preimage
      (isOpen_lt (continuous_apply _).norm continuous_const)⟩

theorem small_iff (i : Fin 2) (x : Space 1) : x ∈ small i ↔
    x ∈ (patch i).source ∧ ‖patch i x 0‖ < 2 := Iff.rfl

theorem inv_small {z : ℂ} (hz : z ≠ 0) : ‖z⁻¹‖ < 2 ↔ 1 / 2 < ‖z‖ := by
  rw [norm_inv,inv_lt_comm₀ (norm_pos_iff.mpr hz) (by norm_num : (0:ℝ) < 2),one_div]

theorem inside {i : Fin 2} (z : ℂ) : affinePoint i z ∈ small i ↔ ‖z‖ < 2 := by
  rw [small_iff,and_iff_right (show affinePoint i z ∈ (patch i).source from (patch i).map_target (mem_univ _)),affine_chart]
  rfl

theorem outside {i j : Fin 2} (hne : i ≠ j) (z : ℂ) :
    affinePoint i z ∈ small j ↔ 1 / 2 < ‖z‖ := by
  by_cases hz : z = 0
  · subst z
    have hh : affinePoint i 0 ∉ (patch j).source :=
      fun h ↦ hne (axis_window i j h).symm
    simp [small_iff,hh]
  rw [other_point j i hne.symm hz,inside,inv_small hz]

theorem small_cover (x : Space 1) : ∃ i, x ∈ small i := by
  obtain ⟨i,hi⟩ := ProjectiveAtlas.cover (basis 1) x
  let j := i.succAbove 0
  have hij : i ≠ j := (i.succAbove_ne 0).symm
  let z := patch i x 0
  have hx : affinePoint i z = x := (congrArg (patch i).symm
    (lineHomeo.apply_symm_apply (patch i x))).trans ((patch i).left_inv hi)
  rw [← hx]
  by_cases hu : ‖z‖ < 2
  · exact ⟨i,(inside z).mpr hu⟩
  exact ⟨j,(outside hij z).mpr (by linarith)⟩

end Annuli

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
