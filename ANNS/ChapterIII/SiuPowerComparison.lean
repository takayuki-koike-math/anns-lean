module

public import ANNS.ChapterIII.SiuProductPower

/-! # ANNS III.2.103. Comparing the canonical density of a unit with powers, including at poles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1960000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}
open WeightedIntegral ComplexGeometry.Multiplier
variable {a B : ℝ}

def potential (a : ℝ) (u : H n → WithBot ℝ) : H n → EReal :=
  extended ∘ scale a ∘ u

def cost (a : ℝ) (q : WithBot ℝ) := EReal.exp (-(extended (scale a q)))

theorem unit_density (a : ℝ) (u : H n → WithBot ℝ) (x : H n) :
    density (fun _ => 1) (potential a u) x = cost a (u x) := by
  simp [density,potential,cost]

theorem cost_anti (ha : 0 < a) : Antitone (cost a) := by
  intro p q h
  apply EReal.exp_monotone
  rw [EReal.neg_le_neg_iff]
  apply extended_mono
  cases p using WithBot.recBotCoe <;> cases q using WithBot.recBotCoe <;>
    simp_all [scale]

theorem cost_power (a d B : ℝ) (hr : 0 < r) :
    cost a (↑(d * log (r^2) + B)) =
      ENNReal.ofReal (exp (-(a*B))) * ENNReal.ofReal (radialPower (a*d) r) := by
  change EReal.exp (-(↑(a*(d*log (r^2)+B)) : EReal)) = _
  rw [← EReal.coe_neg,EReal.exp_coe,← ENNReal.ofReal_mul (exp_pos _).le,
    radialPower,Real.rpow_def_of_pos hr,← exp_add,Real.log_pow]
  push_cast
  congr 2
  ring

theorem cost_lower (ha : 0 < a) (hr : 0 < r) {q : WithBot ℝ}
    (hq : q ≤ ↑(d * log (r^2) + B)) :
    ENNReal.ofReal (radialPower (a*d) r) ≤ ENNReal.ofReal (exp (a*B)) * cost a q := by
  calc
    _ = ENNReal.ofReal (exp (a*B)) * cost a (↑(d * log (r^2) + B)) := by
      rw [cost_power a d B hr,← mul_assoc,← ENNReal.ofReal_mul (exp_pos _).le,
        ← exp_add,add_neg_cancel,exp_zero,ENNReal.ofReal_one,one_mul]
    _ ≤ _ := mul_le_mul_right (cost_anti ha hq) _

theorem cost_upper (ha : 0 < a) (hr : 0 < r) {q : WithBot ℝ}
    (hq : ↑(d * log (r^2) + B) ≤ q) :
    cost a q ≤ ENNReal.ofReal (exp (-(a*B))) * ENNReal.ofReal (radialPower (a*d) r) :=
  (cost_anti ha hq).trans_eq (cost_power a d B hr)

end ANNS.ChapterIII.SiuLevels


