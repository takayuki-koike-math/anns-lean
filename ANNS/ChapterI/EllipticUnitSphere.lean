module

public import ANNS.ChapterI.CoordinatePrincipalSymbol
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A bound uniform over real covectors for a frozen elliptic system

Compactness of the two unit spheres gives a single constant for all
directions and all fiber vectors, including dimension or rank zero.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothPartials CoordinatePDE

variable {n r m : ℕ}

def realCovector (ξ : Fin n → ℝ) : Fin n → ℂ := fun i ↦ ξ i

def EllipticAt (A : Coefficients n r m) (x : Fin n → ℝ) : Prop :=
  ∀ ξ : Fin n → ℝ, ξ ≠ 0 → Injective (symbol A x (realCovector ξ))

theorem symbol_continuous (A : Coefficients n r m) (x : Fin n → ℝ) :
    Continuous (fun z : (Fin n → ℝ) × (Fin r → ℂ) ↦ symbol A x (realCovector z.1) z.2) := by
  apply continuous_pi
  intro a
  simp only [symbol_apply,monomial,realCovector]
  fun_prop

theorem unit_estimate {A : Coefficients n r m} {x : Fin n → ℝ} (h : EllipticAt A x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Fin n → ℝ) (v : Fin r → ℂ),
      ‖ξ‖ = 1 → ‖v‖ = 1 → 1 ≤ C * ‖symbol A x (realCovector ξ) v‖ := by
  let K := Metric.sphere (0 : Fin n → ℝ) 1 ×ˢ Metric.sphere (0 : Fin r → ℂ) 1
  have hK : IsCompact K := (isCompact_sphere _ _).prod (isCompact_sphere _ _)
  let F := fun z : (Fin n → ℝ) × (Fin r → ℂ) ↦ ‖symbol A x (realCovector z.1) z.2‖
  have hp : ∀ z ∈ K, 0 < F z := by
    rintro ⟨ξ,v⟩ ⟨hξ,hv⟩
    simp only [Metric.mem_sphere,dist_zero_right] at hξ hv
    have hn : ξ ≠ 0 := by intro he; simp [he] at hξ
    apply norm_pos_iff.mpr
    intro he
    have hz : v = 0 := h ξ hn (he.trans (map_zero _).symm)
    simp [hz] at hv
  have hc : ContinuousOn (fun z ↦ (F z)⁻¹) K :=
    (symbol_continuous A x).norm.continuousOn.inv₀ (fun z hz ↦ (hp z hz).ne')
  obtain ⟨D,hD⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|D|+1,by positivity,?_⟩
  intro ξ v hξ hv
  have hz : (ξ,v) ∈ K := by simp [K,hξ,hv]
  have hh := hD _ hz
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp _ hz).le)] at hh
  exact (inv_le_iff_one_le_mul₀ (hp _ hz)).mp
    (hh.trans (by linarith [le_abs_self D]))

theorem realCovector_smul (ξ : Fin n → ℝ) (t : ℝ) :
    realCovector (t • ξ) = (t : ℂ) • realCovector ξ := by
  ext i
  simp [realCovector]

theorem homogeneous_bound {A : Coefficients n r m} {x : Fin n → ℝ}
    (hm : 0 < m) (h : EllipticAt A x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Fin n → ℝ) (v : Fin r → ℂ),
      ‖ξ‖ ^ m * ‖v‖ ≤ C * ‖symbol A x (realCovector ξ) v‖ := by
  obtain ⟨C,hC,hh⟩ := unit_estimate h
  refine ⟨C,hC,fun ξ v ↦ ?_⟩
  by_cases hξ : ξ = 0
  · rw [hξ,norm_zero,zero_pow hm.ne',zero_mul]
    positivity
  by_cases hv : v = 0
  · rw [hv,norm_zero,mul_zero]
    positivity
  let u := ‖ξ‖⁻¹ • ξ
  let w := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hx := norm_pos_iff.mpr hξ
  have hy := norm_pos_iff.mpr hv
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx.ne']
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hy.ne']
  have ht : symbol A x (realCovector ξ) v =
      (‖v‖ : ℂ) • ((‖ξ‖ : ℂ)^m • symbol A x (realCovector u) w) := by
    rw [← symbol_homogeneous,← realCovector_smul,← map_smul]
    simp [u,w,smul_inv_smul₀ hx.ne',smul_inv_smul₀ hy.ne']
  rw [ht,norm_smul,norm_smul,norm_pow,Complex.norm_of_nonneg hx.le,Complex.norm_of_nonneg hy.le]
  calc
    _ ≤ ‖ξ‖ ^ m * ‖v‖ * (C * ‖symbol A x (realCovector u) w‖) :=
      le_mul_of_one_le_right (by positivity) (hh u w hu hw)
    _ = _ := by ring

theorem monomial_le (α : MultiIndex n m) (ξ : Fin n → ℝ) :
    ‖monomial α (realCovector ξ)‖ ≤ ‖ξ‖ ^ m := by
  rw [monomial,norm_prod]
  calc
    _ ≤ ∏ i, ‖ξ‖ ^ α.val i := by
      simp only [norm_pow,realCovector,Complex.norm_real]
      gcongr with i
      exact norm_le_pi_norm ξ i
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum,α.property]

end ANNS.EllipticLocal
