module

public import ANNS.ChapterI.ShellSmooth

/-! # Fubini and the Laplacian on compactly supported differences of potentials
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

theorem lap_gap_symm (ha : 0 < a) (hd : 0 < d) (x y : ℂ) :
    Δ (gap a d x) y = Δ (gap a d y) x := by
  rw [lap_gap ha hd,lap_gap ha hd,shell_symm d x y,shell_symm a x y]

theorem lap_gap_zero (ha : 0 < a) (hd : 0 < d) (x y : ℂ) :
    Δ (gap a d x) y = Δ (gap a d 0) (y-x) := by
  rw [lap_gap ha hd,lap_gap ha hd]
  simp only [shell,Function.comp_apply,sqr,sub_zero]

variable {φ : ℂ → ℝ}

theorem gap_prod (ha : 0 < a) (hv : Integrable v) (hφ : Integrable φ) :
    Integrable (uncurry fun x y ↦ v x * (Δ (gap a (4*a) x) y * φ y)) (volume.prod volume) := by
  have hd : 0 < 4*a := by positivity
  have hc := (lap_smooth (gap_smooth ha hd 0)).continuous
  have hk : HasCompactSupport (Δ (gap a (4*a) 0)) :=
    (gap_compact ha (by linarith) 0).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_lap (gap_smooth ha hd 0))
  obtain ⟨B,hB⟩ := hc.bounded_above_of_compact_support hk
  have H : Integrable (fun p : ℂ × ℂ ↦ v p.1 * φ p.2 * Δ (gap a (4*a) 0) (p.2-p.1))
      (volume.prod volume) :=
    (hv.mul_prod hφ).mul_bdd
      (hc.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hB (p.2-p.1))
  refine H.congr (Eventually.of_forall fun p ↦ ?_)
  simp only [Function.uncurry,lap_gap_zero ha hd p.1 p.2]
  ring

theorem smooth_swap (ha : 0 < a) (hv : Integrable v) (hφ : ContDiff ℝ ∞ φ)
    (hk : HasCompactSupport φ) :
    (∫ x,v x * smooth a (Δ φ) x) =
      (mass a)⁻¹ * ∫ y, (∫ x,v x * Δ (gap a (4*a) y) x) * φ y := by
  have he (x : ℂ) : v x * smooth a (Δ φ) x =
      (mass a)⁻¹ * (∫ y,v x * (Δ (gap a (4*a) x) y * φ y)) := by
    rw [smooth,mul_left_comm,integral_const_mul]
    have h : (∫ y,gap a (4*a) x y * Δ φ y) = ∫ y,Δ (gap a (4*a) x) y * φ y :=
      lap_moving hφ hk (fun _ _ ↦ (gap_smooth ha (by positivity : 0 < 4*a) x).contDiffAt)
    rw [h]
  simp_rw [he]
  rw [integral_const_mul,integral_integral_swap (gap_prod ha hv
    (hφ.continuous.integrable_of_hasCompactSupport hk))]
  congr 1
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [← integral_mul_const]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  simp only [lap_gap_symm ha (by positivity : 0 < 4*a) x y,mul_assoc]

end Radial

end ANNS.OneVariable
