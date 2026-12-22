module

public import ANNS.ChapterIII.UniformDirControlDistance

/-! # ANNS III.2.176. Local correction of an approximation by a constant. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
variable {c d : (X → ℝ) → ℝ} {K L : Set X}


namespace Controlled

def mask (η u : X → ℝ) (a : ℝ) := u - η*(u-fun _ => a)

variable {η : X → ℝ}

theorem masked (hη : D.Test η) (hu : D.FiniteEnergy u) (a : ℝ) :
    D.FiniteEnergy (mask η u a) :=
  hu.sub (test_energy (hη.mul_near (fun x _ => (hu.smooth x).sub (C.const D a))))

theorem grad_mask (hη : D.Test η) (hu : D.FiniteEnergy u) (a : ℝ) (x : X) :
    D.grad (mask η u a) x =
      (1 - η x) • D.grad u x - (u x - a) • D.grad η x := by
  have hc := (hu.smooth x).sub (C.const D a)
  rw [mask,grad_sub (hu.smooth x) ((hη.smooth x).mul hc),grad_mul (hη.smooth x) hc,
    grad_sub (hu.smooth x) (C.const D a),D.grad_const,sub_zero,sub_smul,one_smul,Pi.sub_apply]
  abel

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem grad_bound (hη : D.Test η) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x,‖D.grad η x‖^2 ≤ M := by
  have hc : Continuous (fun y => ‖D.grad η y‖ ^ 2) := by
    exact (continuous_iff_continuousAt.mpr fun _ =>
      cont_length (Eventually.of_forall hη.smooth)).pow 2
  obtain ⟨M,h⟩ := hη.compact.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 M,le_max_left _ _,fun x => ?_⟩
  by_cases hx : x ∈ tsupport η
  · exact (le_abs_self _).trans ((h x hx).trans (le_max_right _ _))
  simp [D.grad_out hx]

theorem mask_le (hη : D.Test η) (hb : ∀ x,η x ∈ Icc (0:ℝ) 1) (hu : D.FiniteEnergy u)
    {M : ℝ} (hm : ∀ x,‖D.grad η x‖^2 ≤ M) (a : ℝ) (x : X) :
    ‖D.grad (mask η u a) x‖ ^ 2 ≤
    2 * (‖D.grad u x‖ ^ 2 + M * (tsupport η).indicator (fun y => (u y-a)^2) x) := by
  rw [grad_mask hη hu]
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2)
    ((sq_split _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)))
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hb _).2)]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr (hb _).2) (norm_nonneg _))
      (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (hb _).1)) _
  by_cases hx : x ∈ tsupport η
  · rw [indicator_of_mem hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right (hm _) (sq_nonneg _)
  simp [D.grad_out hx,indicator_of_notMem hx]

end Controlled

end Surface

end ANNS.ChapterIII.Uniformization
