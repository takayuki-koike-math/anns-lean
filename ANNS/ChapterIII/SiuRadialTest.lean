module

public import ANNS.ChapterIII.SiuPeakPsh
public import ANNS.ChapterIII.MultiplierPsh
public import ANNS.ChapterIII.MultiplierRadius
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! # ANNS III.2.103. The exact radial integrability threshold with the squared norm normalization. -/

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

def radialPower (c r : ℝ) := r ^ (-(2*c))

theorem power_nonneg (c : ℝ) (hr : 0 ≤ r) : 0 ≤ radialPower c r :=
  Real.rpow_nonneg hr _

theorem real_dim (n : ℕ) : Module.finrank ℝ (H n) = 2*n := by
  change Module.finrank ℝ (Fin n → ℂ) = 2*n
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex,mul_comm]

theorem power_at_zero [NeZero n] (c : ℝ) (hr : 0 < r) :
    IntegrableOn (fun y : H n => radialPower c ‖y‖) (ball 0 r) volume ↔ c < (n:ℝ) := by
  rw [integrableOn_fun_norm_addHaar (volume : Measure (H n)) (f := radialPower c),real_dim]
  have he : EqOn (fun t : ℝ => t ^ (2*n-1) • radialPower c t)
      (fun t : ℝ => t ^ ((2*(n:ℝ)-1) - 2*c)) (Ioo 0 r) := by
    intro t ht
    simp only [smul_eq_mul,radialPower]
    rw [← Real.rpow_natCast,← Real.rpow_add ht.1,Nat.cast_sub
      (show 1 ≤ 2*n from by have := NeZero.pos n; omega)]
    push_cast
    rw [sub_eq_add_neg (2*(n:ℝ)-1)]
  have hi : IntegrableOn (fun t : ℝ => t ^ ((2*(n:ℝ)-1) - 2*c)) (Ioo 0 r) volume ↔
      c < (n:ℝ) := by
    rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr]
    constructor <;> intro h <;> linarith
  exact Iff.trans ⟨fun h => h.congr_fun he measurableSet_Ioo,
    fun h => h.congr_fun he.symm measurableSet_Ioo⟩ hi

/-- In particular, equality is on the divergent side of the test. -/
theorem power_at [NeZero n] (x : H n) (c : ℝ) (hr : 0 < r) :
    IntegrableOn (fun y => radialPower c ‖y-x‖) (ball x r) volume ↔ c < (n:ℝ) := by
  have hm := (measurePreserving_add_left (volume : Measure (H n)) x).restrict_preimage
    (measurableSet_ball (x := x) (ε := r))
  have hme : Measurable (fun y : H n => radialPower c ‖y-x‖) :=
    (measurable_id.sub measurable_const).norm.pow measurable_const
  rw [← power_at_zero (n := n) c hr]
  unfold IntegrableOn
  rw [← hm.integrable_comp hme.aestronglyMeasurable]
  have he : (fun y => x + y) ⁻¹' ball x r = ball 0 r := by
    ext y
    simp [mem_ball,dist_eq_norm]
  simp only [he,Function.comp_def,add_sub_cancel_left]

end ANNS.ChapterIII.SiuLevels

