module

public import ANNSUedaBridge.WeldingPoles

/-! # ANNS III.3.11. Uniform weighted estimate at every boundary point. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

theorem weighted_near (p : Poles U x pole) (hr : 0 < r) (vr : r ≤ 1)
    (ht : 0 < t) (vt : t ≤ 1) (h : z ∈ closure U) (w : 0 < ε)
    (b : ‖f z‖ ≤ (ε/2)*‖z-x‖) :
    ‖f z‖*r ≤ ε * ‖(z-pole r)*(z-pole t)‖ := by
  rw [norm_mul]
  calc
    _ ≤ ε/2*(2*‖z-pole t‖)*‖z-pole r‖ :=
      mul_le_mul (b.trans (mul_le_mul_of_nonneg_left (p.from_below ht vt h)
        (by positivity))) ((p _ hr vr).2 _ h) hr.le (by positivity)
    _ = _ := by ring

theorem weighted_far (p : Poles U x pole) (hr : 0 < r) (vr : r ≤ 1)
    (ht : 0 < t) (vt : t ≤ 1) (h : z ∈ closure U) (w : 0 < ε)
    (c : 0 < δ) (e : δ ≤ ‖z-x‖) (b : ‖f z‖ ≤ B)
    (m : B*r ≤ ε*(δ/2*(δ/2))) :
    ‖f z‖*r ≤ ε * ‖(z-pole r)*(z-pole t)‖ := by
  rw [norm_mul]
  have i : δ/2 ≤ ‖z-pole r‖ := by linarith [p.from_below hr vr h]
  have j : δ/2 ≤ ‖z-pole t‖ := by linarith [p.from_below ht vt h]
  exact ((mul_le_mul_of_nonneg_right b hr.le).trans m).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul i j (by positivity) (norm_nonneg _)) w.le)

theorem small_pole (ε δ : ℝ) (w : 0 < ε) (c : 0 < δ) (B : ℝ) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ B*r ≤ ε*(δ/2*(δ/2)) := by
  let C := ε*(δ/2*(δ/2))
  have v : 0 < C := by unfold C; positivity
  let r := min 1 (C/(|B|+1))
  have u : 0 < r := by unfold r; positivity
  refine ⟨r,u,min_le_left _ _,?_⟩
  have q : r*(|B|+1) ≤ C := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact le_trans (by rw [mul_comm]; gcongr; linarith [le_abs_self B]) q

end Welding
end
end ANNS.ChapterIII.Dynamics
