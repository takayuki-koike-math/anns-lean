module

public import ANNS.ChapterIII.PshLocalIntegrability
public import ANNS.ChapterIII.EuclideanPair
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # ANNS III.2.82. A nonnegative smooth radial kernel in the Euclidean square length, normalized in the coordinate volume. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

open FubiniStudy

def profile : ContDiffBump (0:ℝ) := ⟨1/4,1,by norm_num,by norm_num⟩

def raw (x : H n) : ℝ := profile (FubiniStudy.sq x)

theorem raw_smooth : ContDiff ℝ ∞ (raw (n := n)) := profile.contDiff.comp smooth_sq

theorem raw_phase {w : ℂ} (hw : ‖w‖ = 1) (x : H n) : raw (w • x) = raw x := by
  rw [raw,sq_smul,hw,one_pow,one_mul,raw]

theorem norm_bound (x : H n) : ‖x‖^2 ≤ FubiniStudy.sq x := by
  let c := Real.sqrt (FubiniStudy.sq x)
  have hc : 0 ≤ c ∧ c^2 = FubiniStudy.sq x :=
    ⟨Real.sqrt_nonneg _,Real.sq_sqrt (FubiniStudy.sq_nonneg x)⟩
  have h : ‖x‖ ≤ c := by
    apply (pi_norm_le_iff_of_nonneg hc.1).mpr
    intro i
    have hi : ‖x i‖^2 ≤ FubiniStudy.sq x :=
      Finset.single_le_sum (fun j _ ↦ _root_.sq_nonneg ‖x j‖) (Finset.mem_univ i)
    nlinarith [hc.1,hc.2]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq hc.2

theorem raw_zero (h : 1 ≤ ‖x‖) : raw x = 0 := by
  apply profile.zero_of_le_dist
  rw [dist_zero_right,Real.norm_of_nonneg (FubiniStudy.sq_nonneg x)]
  change (1:ℝ) ≤ _
  nlinarith [norm_bound x]

theorem raw_compact : HasCompactSupport (raw (n := n)) := by
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : H n) 1) (isClosed_tsupport _)
  apply closure_minimal _ isClosed_closedBall
  intro x hx
  rw [mem_closedBall_zero_iff]
  exact (lt_of_not_ge (fun h ↦ hx (raw_zero h))).le

def mass (n : ℕ) : ℝ := ∫ y : H n, raw y

theorem mass_pos (n : ℕ) : 0 < mass n := by
  apply raw_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    raw_compact (fun _ ↦ profile.nonneg) (x := (0:H n))
  have he : FubiniStudy.sq (0 : H n) = 0 := by simp [FubiniStudy.sq]
  rw [raw,he,profile.one_of_mem_closedBall (mem_closedBall_self profile.rIn_pos.le)]
  exact one_ne_zero

def kernel (x : H n) : ℝ := (mass n)⁻¹ * raw x

theorem kernel_smooth : ContDiff ℝ ∞ (kernel (n := n)) := contDiff_const.mul raw_smooth

theorem kernel_nonneg (x : H n) : 0 ≤ kernel x :=
  mul_nonneg (inv_nonneg.mpr (mass_pos n).le) profile.nonneg

theorem kernel_phase {w : ℂ} (hw : ‖w‖ = 1) (x : H n) : kernel (w • x) = kernel x := by
  rw [kernel,raw_phase hw,kernel]

theorem kernel_zero (h : 1 ≤ ‖x‖) : kernel x = 0 := by rw [kernel,raw_zero h,mul_zero]

theorem kernel_compact : HasCompactSupport (kernel (n := n)) := raw_compact.mul_left

theorem kernel_integral (n : ℕ) : (∫ x : H n, kernel x) = 1 := by
  unfold kernel
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos n).ne'

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
