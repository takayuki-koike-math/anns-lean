module

public import ANNS.ChapterIII.GrauertStrips
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # ANNS III.2.190. The one-variable sine barrier and its exact second derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.GrauertTorus

open ComplexTangent ComplexGeometry Set Filter Function ANNS
open scoped Topology ContDiff
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩
variable {θ a b c : ℝ}
open Real
variable {x s : ℝ}

def scale (a b : ℝ) := π / (b-a)
def angle (a b x : ℝ) := scale a b * (x-a)
def sine (a b x : ℝ) := sin (angle a b x)
def barrier (a b x : ℝ) := -log ((sine a b x)^2)

theorem scale_pos (p : a < b) : 0 < scale a b := div_pos pi_pos (sub_pos.mpr p)

theorem angle_high (p : a < b) : angle a b b = π :=
  div_mul_cancel₀ _ (sub_pos.mpr p).ne'

theorem sine_pos (h : x ∈ Ioo a b) : 0 < sine a b x := by
  have p := h.1.trans h.2
  apply sin_pos_of_pos_of_lt_pi
  · exact mul_pos (scale_pos p) (sub_pos.mpr h.1)
  rw [← angle_high p]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right h.2 a) (scale_pos p)

theorem sine_smooth (a b : ℝ) : ContDiff ℝ ∞ (sine a b) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).sin

theorem barrier_smooth (h : x ∈ Ioo a b) : ContDiffAt ℝ ∞ (barrier a b) x :=
  (((sine_smooth a b).contDiffAt.pow 2).log (pow_ne_zero 2 (sine_pos h).ne')).neg

theorem angle_deriv (a b x : ℝ) : HasDerivAt (angle a b) (scale a b) x := by
  have h := ((hasDerivAt_id' x).sub_const a).const_mul (scale a b)
  rw [mul_one] at h
  exact h

theorem sine_deriv (a b x : ℝ) :
    HasDerivAt (sine a b) (cos (angle a b x) * scale a b) x :=
  (angle_deriv a b x).sin

theorem first (h : x ∈ Ioo a b) :
    deriv (barrier a b) x = (-2 * scale a b) * cos (angle a b x) / sine a b x := by
  have u := (sine_pos h).ne'
  refine ((((sine_deriv a b x).pow 2).log (pow_ne_zero 2 u)).neg).deriv.trans ?_
  rw [Pi.pow_apply]
  field_simp
  ring

theorem second (h : x ∈ Ioo a b) :
    deriv (deriv (barrier a b)) x = 2 * (scale a b)^2 / (sine a b x)^2 := by
  have g : deriv (barrier a b) =ᶠ[𝓝 x]
      fun t => (-2 * scale a b) * cos (angle a b t) / sine a b t :=
    (isOpen_Ioo.eventually_mem h).mono fun _ j => first j
  have d := (((angle_deriv a b x).cos.const_mul (-2 * scale a b)).div
    (sine_deriv a b x) (sine_pos h).ne')
  rw [g.deriv_eq]
  refine d.deriv.trans ?_
  congr 1
  unfold sine
  linear_combination 2 * (scale a b)^2 * sin_sq_add_cos_sq (angle a b x)

theorem second_pos (h : x ∈ Ioo a b) : 0 < deriv (deriv (barrier a b)) x := by
  rw [second h]
  exact div_pos (mul_pos (by norm_num) (pow_pos (scale_pos (h.1.trans h.2)) 2))
    (pow_pos (sine_pos h) 2)

theorem sublevel (h : x ∈ Ioo a b) : barrier a b x ≤ s ↔ exp (-s) ≤ (sine a b x)^2 := by
  rw [barrier,neg_le,← exp_le_exp,exp_log (pow_pos (sine_pos h) _)]

def closedPart (a b s : ℝ) := Icc a b ∩ {x | exp (-s) ≤ (sine a b x)^2}

theorem compact_part (a b s : ℝ) : IsCompact (closedPart a b s) :=
  isCompact_Icc.inter_right (isClosed_le continuous_const ((sine_smooth a b).continuous.pow 2))

theorem part_inside (p : a < b) : closedPart a b s ⊆ Ioo a b := by
  rintro x ⟨⟨l,r⟩,i⟩
  have e : 0 < (sine a b x)^2 := (exp_pos _).trans_le i
  constructor
  · exact l.lt_of_ne (by rintro rfl;simp [sine,angle] at e)
  · exact r.lt_of_ne (by rintro rfl;simp [sine,angle_high p] at e)

end ANNS.ChapterIII.GrauertTorus

