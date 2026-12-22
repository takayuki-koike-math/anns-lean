module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Tactic

/-! # ANNS III.3.11. Analytic degree-one diffeomorphisms in the sine family. -/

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
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

/-- The lift of the sine family, with derivative between 1/2 and 3/2. -/
def wave (t x : ℝ) := x+t + Real.sin (2*Real.pi*x) / (4*Real.pi)

theorem wave_analytic (t x : ℝ) : AnalyticAt ℝ (wave t) x := by
  have h := (Real.analyticAt_sin (x := 2*Real.pi*x)).comp
    (f := fun v => 2*Real.pi*v) (analyticAt_const.mul analyticAt_id)
  exact (analyticAt_id.add analyticAt_const).add (h.div analyticAt_const (by positivity))

theorem wave_derivative (t x : ℝ) :
    HasDerivAt (wave t) (1 + Real.cos (2*Real.pi*x)/2) x := by
  have h := ((hasDerivAt_id' x).add_const t).add
    (((Real.hasDerivAt_sin _).comp x ((hasDerivAt_id' x).const_mul (2*Real.pi))).div_const
      (4*Real.pi))
  convert h using 1
  · rfl
  field_simp [Real.pi_ne_zero]
  ring

theorem wave_positive (t x : ℝ) : 0 < deriv (wave t) x := by
  rw [(wave_derivative t x).deriv]
  linarith [Real.neg_one_le_cos (2*Real.pi*x)]

theorem wave_strict (t : ℝ) : StrictMono (wave t) :=
  strictMono_of_deriv_pos (wave_positive t)

def lift (t : ℝ) : CircleDeg1Lift where
  toFun := wave t
  monotone' := (wave_strict t).monotone
  map_add_one' := by
    intro x
    simp only [wave,mul_add,mul_one,Real.sin_add_two_pi]
    ring

theorem lift_continuous (t : ℝ) : Continuous (lift t) :=
  continuous_iff_continuousAt.mpr (fun x => (wave_analytic t x).continuousAt)

theorem lift_unit (t : ℝ) : IsUnit (lift t) :=
  isUnit_iff_bijective.mpr ⟨(wave_strict t).injective,
    (lift t).continuous_iff_surjective.mp (lift_continuous t)⟩

def diffeo (t : ℝ) : CircleDeg1Liftˣ := (lift_unit t).unit

theorem analytic (t : ℝ) : AnalyticOnNhd ℝ (diffeo t : CircleDeg1Lift) univ :=
  fun x _ => wave_analytic t x

theorem iterates (n : ℕ) (x : ℝ) : Continuous (fun t => (lift t)^[n] x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [iterate_succ_apply']
    change Continuous (fun t => wave t ((lift t)^[n] x))
    unfold wave
    fun_prop

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
