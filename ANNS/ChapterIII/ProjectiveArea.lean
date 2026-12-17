module

public import ANNS.ChapterIII.OrientedPlane
public import ANNS.ChapterIII.ReciprocalIntegral
public import ANNS.ChapterIII.ProjectiveLineCurvature

/-! # ANNS III.2.23. Full-chart integration, independent of the affine chart and of a null-set convention -/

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

abbrev ChartField := Fin 2 → H 1 → Alg 1

/-- The transition law for the dx ∧ dy coefficient. -/
def Consistent (f : ChartField) : Prop :=
  ∀ i j, i ≠ j → ∀ z : ℂ, z ≠ 0 →
    chartDensity (f i) z = ‖z‖⁻¹ ^ 4 * chartDensity (f j) z⁻¹

def chartIntegral (f : ChartField) (i : Fin 2) := ∫ z, chartDensity (f i) z

/-- The z-chart (Z¹ ≠ 0). The omitted point contributes no area. -/
def integral (f : ChartField) := chartIntegral f 1

theorem integral_eq (f : ChartField) (hf : Consistent f) (i : Fin 2) :
    integral f = chartIntegral f i := by
  by_cases h : i = 1
  · subst i; rfl
  rw [integral,chartIntegral,inversion_integral,chartIntegral]
  apply integral_congr_ae
  filter_upwards [full] with z hz
  exact (hf i 1 h z hz).symm

theorem integral_restrict (f : ChartField) (i j : Fin 2) (hne : i ≠ j) :
    chartIntegral f j = ∫ z in {u | affinePoint j u ∈ (patch i).source}, chartDensity (f j) z := by
  rw [Measure.restrict_eq_self_of_ae_mem (s := {u | affinePoint j u ∈ (patch i).source})
    (missed_null i j hne)]
  rfl

theorem area_omega (i : Fin 2) :
    chartDensity (omega i) = chartDensity (omegaCoeff 1 scale) :=
  congrArg chartDensity (funext (omega_eq i))

theorem area_chern (i : Fin 2) (z : ℂ) :
    chartDensity (chern i) z = 2 * chartDensity (omega i) z := by
  rw [chartDensity,chern_eq,← Complex.ofReal_ofNat (n := 2),Complex.coe_smul,map_smul]
  rfl

theorem compatible_omega : Consistent omega := by
  intro i j h z hz
  rw [area_omega,area_omega,chartDensity,chartDensity,omegaCoeff_eq,omegaCoeff_eq,
    area_volume,area_volume,Complex.ofReal_re,Complex.ofReal_re]
  have he := reciprocal_coeff (z := lineHomeo z⁻¹) (w := lineHomeo z) (inv_inv _).symm
    (show lineHomeo z⁻¹ 0 ≠ 0 from inv_ne_zero hz)
  rw [he,norm_neg,norm_pow,show lineHomeo z⁻¹ 0 = z⁻¹ from rfl,norm_inv]
  ring

theorem compatible_chern : Consistent chern := by
  intro i j h z hz
  rw [area_chern,area_chern,compatible_omega i j h z hz]
  ring

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
