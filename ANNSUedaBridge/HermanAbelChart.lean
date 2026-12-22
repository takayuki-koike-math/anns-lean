module

public import ANNSUedaBridge.HermanAbelContinue
public import ANNSUedaBridge.CollarInverse

/-! # ANNS III.3.11. A local chart on a slightly enlarged vertical fundamental interval. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open CircleKAM CircleDeg1Lift
variable {V W : CircleDeg1Liftˣ} {b c : ℝ → ℝ} {x y t α r : ℝ} {m n : ℤ} {k : ℕ}
open Complex
variable {F G B : ℂ → ℂ} {z w : ℂ} {ε : ℝ} {A : ℝ ≃o ℝ}

def longInterval := Icc (-1/25:ℝ) (1+1/25)
def shortInterval := Icc (-1/40:ℝ) (1+1/40)

theorem unit_inside : Icc (0:ℝ) 1 ⊆ longInterval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

theorem short_inside : shortInterval ⊆ longInterval :=
  Icc_subset_Icc (by norm_num) (by norm_num)

structure PeriodChart (V : CircleDeg1Liftˣ) (F B : ℂ → ℂ) (r : ℝ) : Prop where
  near : ∀ z, ‖B z-z‖ ≤ 1/10000
  hol : ∀ z : ℂ, -1/16 < z.re → z.re < 1+1/16 → |z.im| < r+50 → AnalyticAt ℂ B z
  axis : ∀ x ∈ longInterval, (B x).im = 0
  seam : ∀ᶠ x : ℝ in 𝓝 0, B (x+1) = scaled V F (B x)

theorem PeriodChart.buffer (a : PeriodChart V F B r)
    (j : z.re ∈ longInterval) (p : |z.im| < r+40) : Renormalization.Buffer B z := by
  refine ⟨a.near,?_⟩
  intro w d
  rw [dist_eq_norm] at d
  have l := abs_lt.mp ((abs_re_le_norm _).trans_lt d)
  have q := abs_lt.mp ((abs_im_le_norm _).trans_lt d)
  rw [sub_re] at l
  rw [sub_im] at q
  exact (a.hol _ (by linarith [j.1]) (by linarith [j.2])
    (abs_lt.mpr (by constructor <;> linarith [abs_lt.mp p]))).differentiableAt

def realChart (V : CircleDeg1Liftˣ) (B : ℂ → ℂ) (x : ℝ) := firstLength V * (B x).re

theorem PeriodChart.real_value (a : PeriodChart V F B r) (h : x ∈ longInterval) :
    (realChart V B x:ℂ) = (firstLength V:ℂ) * B x := by
  have t := re_add_im (B x)
  rw [a.axis _ h,ofReal_zero,zero_mul,add_zero] at t
  rw [realChart,ofReal_mul,t]

end Herman
end
end ANNS.ChapterIII.Dynamics
