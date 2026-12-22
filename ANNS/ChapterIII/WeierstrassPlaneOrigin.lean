module

public import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
public import Mathlib.Analysis.Meromorphic.IsolatedZeros
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! # ANNS v1.2 p.516. Weierstrass coordinates at the origin

In the homogeneous coordinates [1 : ℘ : ℘'] multiply all three entries by
z^3 at the origin. The two nonconstant entries extend as z * X₀ and Y₀,
with X₀(0) = 1 and Y₀(0) = -2.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5200
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open Filter Set
open scoped Topology PeriodPair
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

variable (L : PeriodPair) {x y z : ℂ}

theorem punctured (x : ℂ) : ∀ᶠ z in 𝓝[≠] x, z ∉ L.lattice := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (L.compl_lattice_sdiff_singleton_mem_nhds x)] with z hz he
  exact fun hl ↦ he ⟨hl,hz⟩

def X₀ (z : ℂ) : ℂ := 1 + z ^ 2 * L.weierstrassPExcept 0 z
def Y₀ (z : ℂ) : ℂ := -2 + z ^ 3 * L.derivWeierstrassPExcept 0 z

theorem X₀_zero : X₀ L 0 = 1 := by simp [X₀]
theorem Y₀_zero : Y₀ L 0 = -2 := by simp [Y₀]

theorem X₀_analytic : AnalyticAt ℂ (X₀ L) 0 :=
  analyticAt_const.add ((analyticAt_id.pow _).mul (L.analyticAt_weierstrassPExcept 0))

theorem Y₀_analytic : AnalyticAt ℂ (Y₀ L) 0 :=
  analyticAt_const.add ((analyticAt_id.pow _).mul (L.analyticAt_derivWeierstrassPExcept 0))

theorem X₀_eq (hz : z ≠ 0) : X₀ L z = z ^ 2 * ℘[L] z := by
  have h : L.weierstrassPExcept 0 z = ℘[L] z + (1 / (0 : ℂ) ^ 2 - 1 / (z - 0) ^ 2) :=
    L.weierstrassPExcept_def 0 z
  rw [X₀,h,zero_pow (by decide : (2 : ℕ) ≠ 0),div_zero,sub_zero]
  field_simp
  ring

theorem Y₀_eq (hz : z ≠ 0) : Y₀ L z = z ^ 3 * ℘'[L] z := by
  have h : L.derivWeierstrassPExcept 0 z = ℘'[L] z + 2 / (z - 0) ^ 3 :=
    L.derivWeierstrassPExcept_def 0 z
  rw [Y₀,h,sub_zero]
  field_simp
  ring

theorem Y₀_ne : ∀ᶠ z in 𝓝 (0 : ℂ), Y₀ L z ≠ 0 :=
  (Y₀_analytic L).continuousAt.eventually_ne (by rw [Y₀_zero]; norm_num)

theorem derivative_near_origin : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘'[L] z ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin,(Y₀_ne L).filter_mono nhdsWithin_le_nhds] with z hz hy
  exact fun h ↦ hy (by rw [Y₀_eq L (show z ≠ 0 from hz),h,mul_zero])

theorem local_coordinate : HasDerivAt (fun z : ℂ ↦ z * X₀ L z / Y₀ L z) (-(1 / 2)) 0 := by
  have h := ((hasDerivAt_id (0 : ℂ)).mul (X₀_analytic L).differentiableAt.hasDerivAt).div
    (Y₀_analytic L).differentiableAt.hasDerivAt (by rw [Y₀_zero]; norm_num)
  norm_num [id,X₀_zero,Y₀_zero] at h
  exact h

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
