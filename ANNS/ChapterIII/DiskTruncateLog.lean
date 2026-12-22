module

public import ANNS.ChapterIII.DiskCountableObstacle

/-! # ANNS III.2.88. Continuous truncations of the logarithm of the sum of squared equations. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate
variable {ι : Type} [Fintype ι] {F : ι → H n → ℂ} {A C : Set (H n)} {r a : ℝ}

def normSum (F : ι → H n → ℂ) (z : H n) : ℝ :=
  sumSq (fun i => F i z)

def poleSum (F : ι → H n → ℂ) (z : H n) : WithBot ℝ :=
  potential (fun i => F i z)

theorem normSum_cont (hf : ∀ i, AnalyticOnNhd ℂ (F i) U) :
    ContinuousOn (normSum F) U :=
  continuousOn_finsetSum _ (fun i _ => (hf i).continuousOn.norm.pow 2)

theorem poleSum_psh (ho : IsOpen U) (hf : ∀ i, AnalyticOnNhd ℂ (F i) U) :
    Psh U (poleSum F) := by
  cases isEmpty_or_nonempty ι with
  | inl h =>
    have he : poleSum F = fun _ => ⊥ := funext fun _ => pole.mpr (fun i => isEmptyElim i)
    rw [he]
    exact constant _ _
  | inr h => exact log_sum_psh ho F hf

theorem cut_formula (b : ℝ) (F : ι → H n → ℂ) (z : H n) :
    cut b (poleSum F) z = Real.log (max (Real.exp b) (normSum F z)) := by
  have he (c : ℝ) : cut b (poleSum F) z < c ↔
      Real.log (max (Real.exp b) (normSum F z)) < c := by
    rw [cut_lt,Real.log_lt_iff_lt_exp ((Real.exp_pos _).trans_le (le_max_left _ _)),
      max_lt_iff,Real.exp_lt_exp,poleSum,potential_lt]
    rfl
  exact le_antisymm (le_of_not_gt fun h => lt_irrefl _ ((he _).mpr h))
    (le_of_not_gt fun h => lt_irrefl _ ((he _).mp h))

theorem cps_trunc_log (ho : IsOpen U) (hf : ∀ i, AnalyticOnNhd ℂ (F i) U)
    (b : ℝ) (hx : x ∈ U) : CPS (cut b (poleSum F)) x := by
  apply CPS.of_open ho hx
  · exact ((constant _ (↑b)).max (poleSum_psh ho hf) ho).congr ho
      fun z _ => (coe_cut b (poleSum F) z).symm
  rw [funext (cut_formula b F)]
  intro z hz
  exact (continuousWithinAt_const.max (normSum_cont hf z hz)).log
    ((Real.exp_pos _).trans_le (le_max_left _ _)).ne'

theorem trunc_lower (h : normSum F x ≠ 0) (b : ℝ) :
    Real.log (normSum F x) ≤ cut b (poleSum F) x := by
  rw [cut_formula]
  exact Real.log_le_log ((sumSq_nonneg _).lt_of_ne h.symm) (le_max_right _ _)

end ANNS.ChapterIII.DiskExtension

