module

public import ANNS.ChapterI.CarlemanDistance

/-! # The nearest point to a zero germ admits a strictly separating defining function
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

namespace ANNS.Carleman
open Metric

variable {n : ℕ} {a : Mat n} {u v φ : Scalar n} {Y Z : Vec n} {x : X n}
variable {ι : Type*} [Fintype ι] {f : ι → Scalar n} {K H B s τ : ℝ}

def separator (c x : X n) : Scalar n :=
  fun y ↦ rho c x + ((-1) * rho c y + (-1) * rho x y)

theorem separator_smooth (c x : X n) : ContDiff ℝ ∞ (separator c x) :=
  contDiff_const.add ((contDiff_const.mul (rho_smooth c)).add (contDiff_const.mul (rho_smooth x)))

theorem separator_zero (c x : X n) : separator c x x = 0 := by simp [separator,rho_self]

theorem separator_regular {c : X n} (h : x ≠ c) : dx (separator c x) x ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  intro he
  have he' : d i (separator c x) x = 0 := congrFun he i
  have hc := (contDiff_const (c := (-1:ℝ))).mul (rho_smooth c)
  have hx := (contDiff_const (c := (-1:ℝ))).mul (rho_smooth x)
  unfold separator at he'
  rw [d_add i contDiff_const (hc.add hx),d_const,d_add i hc hx,
    d_const_mul i _ (rho_smooth c),d_const_mul i _ (rho_smooth x),d_rho,d_rho,
    Pi.zero_apply] at he'
  exact hi (by linarith)

theorem separator_neg {c y : X n} (h : rho c x ≤ rho c y) (hy : y ≠ x) :
    separator c x y < 0 := by
  have hp : 0 < rho x y := size_pos (sub_ne_zero.mpr hy)
  unfold separator
  linarith

omit [Fintype ι] in
theorem contact {U : Set (X n)} (ho : IsOpen U) (hx : x ∈ U)
    (hz : x ∈ closure {y | ZeroNear f y}) (hn : ¬ ZeroNear f x) :
    ∃ y ∈ U,¬ ZeroNear f y ∧ ∃ c : X n,y ≠ c ∧
      ∀ᶠ z in 𝓝 y,¬ ZeroNear f z → z ≠ y → separator c y z < 0 := by
  obtain ⟨r,hr,hu⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  have he : ∀ᶠ c in 𝓝 x,rho c x < (r/3)^2 :=
    (rho_continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.eventually
      (gt_mem_nhds (show rho x x < (r/3)^2 by rw [rho_self]; positivity))
  obtain ⟨c,⟨hc,hcx⟩,hc₀⟩ := mem_closure_iff_nhds.mp hz _
    (inter_mem he (ball_mem_nhds x (by positivity : 0 < r/3)))
  let K := closedBall x r \ {y | ZeroNear f y}
  have hK : IsCompact K := (isCompact_closedBall x r).diff (open_zero f)
  have h₀ : x ∈ K := ⟨mem_closedBall_self hr.le,hn⟩
  obtain ⟨y,hy,hm⟩ := hK.exists_isMinOn ⟨x,h₀⟩ (rho_smooth c).continuous.continuousOn
  have hy' := rho_guard (by positivity : 0 < r/3) (lt_of_le_of_lt (hm h₀) hc)
  have hball : y ∈ ball x r := mem_ball.mpr (by linarith [dist_triangle y c x,mem_ball.mp hcx])
  refine ⟨y,hu hy.1,hy.2,c,fun h ↦ hy.2 (h.symm ▸ hc₀),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hball] with z hz h₁ h₂
  exact separator_neg (hm ⟨ball_subset_closedBall hz,h₁⟩) h₂

end ANNS.Carleman
