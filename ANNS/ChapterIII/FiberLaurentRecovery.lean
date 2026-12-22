module

public import ANNS.ChapterIII.FiberCircleFunctional

/-! # ANNS III.2.205–207. Uniqueness of a Laurent series on one circle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Laurent

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Set Function Metric Filter ANNS.AnnularCauchy Oka.Cauchy
open scoped Real Topology
variable {R S r ρ : ℝ} {u w z : ℂ} {n k : ℤ} {f g : ℂ → ℂ}

def SeriesOn (R : ℝ) (f : ℂ → ℂ) (a : ℤ → ℂ) : Prop :=
  ∀ z ∈ Loop R, HasSum (fun k : ℤ => a k * z ^ k) (f z)

variable {a : ℤ → ℂ}

def weighted (hR : 0 < R) (a : ℤ → ℂ) (n k : ℤ) : C(↥(Loop R),ℂ) :=
  a k • monomial hR (k + (-n-1))

theorem weighted_apply (hR : 0 < R) (a : ℤ → ℂ) (n k : ℤ) (z : Loop R) :
    weighted hR a n k z = z.val ^ (-n-1) * (a k * z.val ^ k) := by
  change a k * (z.val ^ (k + (-n-1))) = _
  rw [zpow_add₀ (nz hR z.property)]
  ring

theorem weighted_integral (hR : 0 < R) (a : ℤ → ℂ) (n k : ℤ) :
    integrate hR (weighted hR a n k) = if k = n then a n else 0 := by
  rw [weighted,map_smul,integrate_monomial,smul_eq_mul]
  by_cases h : k = n
  · subst k
    rw [ite_eq_left (by omega),ite_eq_left rfl,mul_one]
  rw [ite_eq_right (by omega),ite_eq_right h,mul_zero]

theorem SeriesOn.normal (h : SeriesOn R f a) (hR : 0 < R) (n : ℤ) :
    Summable (weighted hR a n) := by
  have hz : (R:ℂ) ∈ Loop R := mem_sphere_zero_iff_norm.mpr
    (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hs := (h _ hz).summable.norm.mul_left (R ^ (-n-1))
  refine Summable.of_norm_bounded hs ?_
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro z
  rw [weighted_apply,norm_mul,norm_zpow,norm_mul,norm_zpow,norm_mul,norm_zpow,
    mem_sphere_zero_iff_norm.mp z.property,mem_sphere_zero_iff_norm.mp hz]

theorem SeriesOn.recover (h : SeriesOn R f a) (hR : 0 < R) (n : ℤ) :
    coefficient R f n = a n := by
  let v := ∑' k, weighted hR a n k
  have s : HasSum (weighted hR a n) v := (h.normal hR n).hasSum
  have e : integrate hR v = coefficient R f n := by
    apply integrate_eq
    intro z hz
    exact ((ContinuousMap.evalCLM ℂ (⟨z,hz⟩ : Loop R)).hasSum s).unique
      (((h z hz).mul_left (z ^ (-n-1))).congr_fun
        (fun k => weighted_apply hR a n k ⟨z,hz⟩))
  rw [← e]
  exact ((integrate hR).hasSum s).unique
    ((hasSum_ite_eq n (a n)).congr_fun (fun k => weighted_integral hR a n k))

theorem SeriesOn.unique {b : ℤ → ℂ} (h : SeriesOn R f a) (k : SeriesOn R f b)
    (hR : 0 < R) : a = b :=
  funext fun n => (h.recover hR n).symm.trans (k.recover hR n)

end ANNS.ChapterIII.FiberExpansion.Laurent

