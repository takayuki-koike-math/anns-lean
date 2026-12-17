module

public import ANNS.ChapterIII.PlaneMass
public import ANNS.ChapterIII.ComplexOrientation
public import ANNS.ChapterIII.TopCoefficient
public import ANNS.ChapterIII.ProjectiveInfinity

/-! # ANNS III.2.23. Oriented area coefficient and its normalization -/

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
open scoped TensorProduct

/-- Real coefficient of dx ∧ dy. On a real two-form the imaginary part vanishes. -/
def area : Alg 1 →ₗ[ℝ] ℝ :=
  (2 : ℝ) • Complex.reCLM.toLinearMap.comp ((Bidegree.density 1).restrictScalars ℝ)

theorem area_eq (w : Alg 1) : area w = 2 * (Bidegree.density 1 w).re := rfl

theorem area_volume (u : ℂ) :
    area (u • Bidegree.volume 1) = 2*u.re := by
  rw [area_eq,map_smul,density_volume,smul_eq_mul,mul_one]

theorem oriented : area (orientedVolume 1) = 1 := by
  have e := area_volume 1
  rw [one_smul,volume_real,pow_one,← Complex.ofReal_ofNat (n := 2),
    Complex.coe_smul,map_smul,smul_eq_mul,Complex.one_re] at e
  linarith

def chartDensity (u : H 1 → Alg 1) (z : ℂ) := area (u (lineHomeo z))

theorem chartDensity_fs (z : ℂ) :
    chartDensity (omegaCoeff 1 scale) z = scale * FubiniStudy.density z := by
  rw [chartDensity,omegaCoeff_eq,area_volume,Complex.ofReal_re,coefficient,radial,sq_one,
    one_mul,FubiniStudy.density]
  change 2 * (scale / (1 + ‖z‖^2)^2) = _
  ring

theorem plane_fs : (∫ z, chartDensity (omegaCoeff 1 scale) z) = 1 := by
  simp_rw [chartDensity_fs]
  rw [integral_const_mul,plane_mass,scale,inv_mul_cancel₀ (by positivity : 2 * Real.pi ≠ 0)]

theorem integrable_fs : Integrable (chartDensity (omegaCoeff 1 scale)) :=
  by
    by_contra hn
    have e := plane_fs
    rw [integral_undef hn] at e
    exact zero_ne_one e

end ProjectiveMetric

end ANNS.ChapterIII.ComplexGeometry
