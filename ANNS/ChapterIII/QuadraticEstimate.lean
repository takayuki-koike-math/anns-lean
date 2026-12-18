module

public import ANNS.ChapterIII.PshLocalization
public import ANNS.ChapterIII.HessianTrace

/-! # ANNS III.2.81. A uniform second-order estimate from the Fréchet mean value bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Plane

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace
open scoped Laplacian

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}

abbrev B (f : E → ℝ) (x : E) := fderiv ℝ (fderiv ℝ f) x

def polynomial (f : E → ℝ) (x v : E) : ℝ := f x + fderiv ℝ f x v + (2:ℝ)⁻¹ * B f x v v

def residual (f : E → ℝ) (x y : E) : ℝ := f y - polynomial f x (y-x)

theorem polynomial_derivative (hf : ContDiffAt ℝ 2 f x) (y : E) :
    HasFDerivAt (fun z ↦ polynomial f x (z-x)) (fderiv ℝ f x + B f x (y-x)) y := by
  have hs := hf.isSymmSndFDerivAt (by simp)
  have hd : HasFDerivAt (fun z : E ↦ z-x) (ContinuousLinearMap.id ℝ E) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const x
  have he := (((B f x).hasFDerivAt.comp y hd).clm_apply hd).const_smul (2:ℝ)⁻¹
  have h₁ := ((fderiv ℝ f x).hasFDerivAt.comp y hd).const_add (f x)
  convert h₁.add he using 1
  · rfl
  ext v
  change fderiv ℝ f x v + B f x (y-x) v =
    fderiv ℝ f x v + (2:ℝ)⁻¹ * (B f x (y-x) v + B f x v (y-x))
  unfold B
  rw [hs v (y-x)]
  ring

theorem quadratic_estimate (hf : ContDiffAt ℝ 2 f x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - polynomial f x (y-x)| ≤ ε * ‖y-x‖^2 := by
  have hd := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    ((hf.eventually (by simp)).and (hd.hasFDerivAt.isLittleO.def hε))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let W := closedBall x ‖y-x‖
  have hw : W ⊆ ball x r := closedBall_subset_ball (mem_ball_iff_norm.mp hy)
  let T := fun z ↦ fderiv ℝ f z - (fderiv ℝ f x + B f x (z-x))
  have ht : ∀ z ∈ W, HasFDerivWithinAt (residual f x) (T z) W z :=
    fun z hz ↦ (((hs (hw hz)).1.differentiableAt (by norm_num)).hasFDerivAt.sub
      (polynomial_derivative hf z)).hasFDerivWithinAt
  have hb : ∀ z ∈ W, ‖T z‖ ≤ ε * ‖y-x‖ := by
    intro z hz
    unfold T
    rw [← sub_sub]
    exact (hs (hw hz)).2.trans (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hz) hε.le)
  have he := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_hasFDerivWithin_le ht hb
    (mem_closedBall_self (norm_nonneg _)) (mem_closedBall_iff_norm.mpr le_rfl)
  have hh : residual f x x = 0 := by simp [residual,polynomial]
  rw [hh,sub_zero,Real.norm_eq_abs,mul_assoc,← sq] at he
  exact he

end ANNS.ChapterIII.Plurisubharmonic.Plane
