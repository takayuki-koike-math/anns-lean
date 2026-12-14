module

public import ANNS.ChapterI.PositiveTest

/-! # Differences of logarithmic regularizations are nonnegative compact tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

open TopologicalSpace
variable {Ω : Opens ℂ}

abbrev disk (a : ℝ) (z : ℂ) := closedBall z (√(2*a))
def mean (a : ℝ) (v : ℂ → ℝ) (z : ℂ) := π⁻¹ * ∫ x,shell a z x * v x
def gap (a d : ℝ) (z : ℂ) := potential d z - potential a z

theorem radius_mono (h : a ≤ d) : √(2*a) ≤ √(2*d) := sqrt_le_sqrt (by linarith)

theorem disk_mono (h : a ≤ d) : disk a z ⊆ disk d z :=
  closedBall_subset_closedBall (radius_mono h)

theorem gap_nonneg (ha : 0 < a) (h : a ≤ d) (z x : ℂ) : 0 ≤ gap a d z x :=
  sub_nonneg.mpr (L_scale ha h _)

theorem gap_smooth (ha : 0 < a) (hd : 0 < d) (z : ℂ) :
    ContDiff ℝ ∞ (gap a d z) := (potential_smooth hd z).sub (potential_smooth ha z)

theorem gap_support (ha : 0 < a) (h : a ≤ d) (z : ℂ) : tsupport (gap a d z) ⊆ disk d z := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_iff_norm,le_sqrt (norm_nonneg _) (mul_nonneg (by norm_num) (ha.le.trans h))]
  by_contra! he
  apply hx
  rw [gap,Pi.sub_apply,potential,potential,Function.comp_apply,Function.comp_apply,
    sqr,L_log (ha.trans_le h) he.le,L_log ha (by linarith),sub_self]

theorem gap_compact (ha : 0 < a) (h : a ≤ d) (z : ℂ) : HasCompactSupport (gap a d z) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (gap_support ha h z)

theorem lap_gap (ha : 0 < a) (hd : 0 < d) (z x : ℂ) :
    Δ (gap a d z) x = 4 * shell d z x - 4 * shell a z x := by
  rw [gap,ContDiffAt.laplacian_sub ((potential_smooth hd z).contDiffAt.of_le (by simp))
    ((potential_smooth ha z).contDiffAt.of_le (by simp)),lap_potential hd,lap_potential ha]

theorem shell_symm (a : ℝ) (z x : ℂ) : shell a z x = shell a x z := by
  simp only [shell,k,Function.comp_apply,sqr,norm_sub_rev z x]

theorem gap_symm (a d : ℝ) (z x : ℂ) : gap a d z x = gap a d x z := by
  simp only [gap,potential,Pi.sub_apply,Function.comp_apply,sqr,norm_sub_rev z x]

theorem local_product {g : ℂ → ℝ} (hv : LocallyIntegrableOn v U)
    (hg : Continuous g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    Integrable (fun x ↦ g x * v x) := by
  simp_rw [mul_comm (g _)]
  exact int_on_support hc (hv.integrableOn_compact_subset hs hc) hg Subset.rfl

theorem mean_int (hv : LocallyIntegrableOn v U) (ha : 0 < a) (hs : disk a z ⊆ U) :
    Integrable (fun x ↦ shell a z x * v x) :=
  local_product hv (shell_smooth a z).continuous (shell_compact ha z)
    ((shell_support ha z).trans hs)

theorem integral_gap_lap (hv : LocallyIntegrableOn v U) (ha : 0 < a) (h : a ≤ d)
    (hs : disk d z ⊆ U) :
    (∫ x,v x * Δ (gap a d z) x) = 4 * π * (mean d v z - mean a v z) := by
  have hd := ha.trans_le h
  have e (x : ℂ) : v x * Δ (gap a d z) x =
      4 * (shell d z x * v x) - 4 * (shell a z x * v x) := by rw [lap_gap ha hd];ring
  simp_rw [e]
  rw [integral_sub ((mean_int hv hd hs).const_mul _) ((mean_int hv ha
    ((disk_mono h).trans hs)).const_mul _),integral_const_mul,integral_const_mul,mean,mean]
  field_simp

theorem mean_mono (hv : LocallyIntegrableOn v Ω) (hpos : SemiPositive Ω v)
    (ha : 0 < a) (h : a ≤ d) (hs : disk d z ⊆ Ω) :
    mean a v z ≤ mean d v z := by
  let ψ : RealTest Ω := ⟨gap a d z,gap_smooth ha (ha.trans_le h) z,gap_compact ha h z,
    (gap_support ha h z).trans hs⟩
  have hh : 0 ≤ ∫ x,v x * Δ (gap a d z) x := (semiPositive_iff hv).mp hpos ψ (gap_nonneg ha h z)
  rw [integral_gap_lap hv ha h hs] at hh
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by positivity))

end Radial

end ANNS.OneVariable
