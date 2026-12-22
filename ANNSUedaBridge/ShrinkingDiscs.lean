module

public import ANNS.ChapterIII.FiberCriticalCocycle

/-! # ANNS IV.1.44. A countable cofinal family of discs and the numerical threshold. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace LinearTube
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open Laurent Sharp Kazama

def radius (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem positive (n : ℕ) : 0 < radius n := by
  unfold radius
  positivity

theorem decreases : Antitone radius := fun _ _ h =>
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

theorem tends : Tendsto radius atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem smaller (i : ℕ) {R : ℝ} (h : 0 < R) : ∃ j,i ≤ j ∧ radius j < R :=
  ((eventually_ge_atTop i).and (tends.eventually (gt_mem_nhds h))).exists

def stageDisc (n : ℕ) : Opens ℂ := disc false (radius n)

theorem radial (n : ℕ) : Radial (stageDisc n) := disk false (positive n)

theorem nested : Antitone stageDisc := fun _ _ h => subdisk false (decreases h)

theorem inside {ρ : ℝ} (hp : 0 < ρ) (i : ℕ) :
    ∃ j,i ≤ j ∧ Overlap.Inside (stageDisc i) (stageDisc j) ρ := by
  obtain ⟨j,l,hj⟩ := smaller i (mul_pos hp (positive i))
  exact ⟨j,l,inside_disk hp (nested l) (fun _ hw =>
    le_trans (mem_disc.mp hw).1.le hj.le) (radial j)⟩

end LinearTube
end
end ANNS.ChapterIV.JetTopology
