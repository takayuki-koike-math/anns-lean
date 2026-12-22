module

public import ANNS.ChapterIII.RealSubmean
public import ANNS.ChapterIII.CircleTaylor

/-! # ANNS III.2.81. Strict circle inequalities after adding ε|z|², and necessity via the second-order estimate. -/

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

variable {U : Set ℂ} {f g : ℂ → ℝ} {x z : ℂ} {r ε : ℝ}

def perturb (f : ℂ → ℝ) (ε : ℝ) : ℂ → ℝ := f + ε • (fun z : ℂ ↦ ‖z‖^2)

theorem submean_perturb (hf : ContDiffAt ℝ 2 f x) (hd : 0 ≤ Δ f x) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), perturb f ε x ≤ circleAverage (perturb f ε) x r := by
  filter_upwards [approximation hf hε] with r hr
  have hh : CircleIntegrable (ε • (fun z : ℂ ↦ ‖z‖^2)) x r :=
    (continuous_const.smul (continuous_norm.pow 2)).continuousOn.circleIntegrable'
  rw [perturb,circleAverage_add hr.1 hh,circleAverage_smul,circle_norm,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  linarith [(abs_le.mp hr.2).1,mul_nonneg (sq_nonneg r) hd]

theorem perturb_subharmonic (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hd : ∀ z ∈ U, 0 ≤ Δ f z) (hε : 0 < ε) :
    SubharmonicOn (ofReal (perturb f ε)) U :=
  of_mean ho (hf.continuousOn.add (continuous_const.smul (continuous_norm.pow 2)).continuousOn)
    fun z hz ↦ submean_perturb (hf.contDiffAt (ho.mem_nhds hz)) (hd z hz) hε

theorem laplacian_nonneg (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hu : SubharmonicOn (ofReal f) U) (hx : x ∈ U) : 0 ≤ Δ f x := by
  by_contra! h
  let ε := -Δ f x / 8
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨r,⟨hr,hs⟩,_,ha⟩ := ((small_discs (ho.mem_nhds hx)).and
    (approximation (hf.contDiffAt (ho.mem_nhds hx)) he)).exists
  have hm := mean hf.continuousOn hu hr hs
  have hp := (abs_le.mp ha).2
  unfold ε at hp
  linarith [mul_neg_of_pos_of_neg (sq_pos_of_pos hr) h]

end ANNS.ChapterIII.Plurisubharmonic.Plane
