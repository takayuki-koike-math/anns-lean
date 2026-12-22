module

public import ANNS.ChapterIII.LocalGeneratorMatrix

/-! # ANNS III.2.104. Logarithmic comparison by bounded matrices, including the common pole set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open Oka (HolGerm)
open Oka.HolGerm VanishingOrder Poles
open scoped ENat Weierstrass
variable [NormedSpace ℂ E] [FiniteDimensional ℂ E] {k m : ℕ} {f : E → ℂ}

variable {ι κ : Type} [Fintype ι] [Fintype κ]
    {g : ι → E → ℂ} {p : κ → E → ℂ}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] in
theorem system_le {x : E} {B : ℝ} (hB : 0 < B)
    (he : sumSq (fun i ↦ g i x) ≤ B * sumSq (fun j ↦ p j x)) :
    system g x ≤ system p x + (Real.log B : ℝ) := by
  let v := fun i ↦ g i x
  let u := fun j ↦ p j x
  by_cases hv : sumSq v = 0
  · rw [(system_pole g x).mpr (sumSq_zero.mp hv)]
    exact bot_le
  have hp := (sumSq_nonneg v).lt_of_ne (Ne.symm hv)
  have hu := pos_of_mul_pos_right (hp.trans_le he) hB.le
  change potential v ≤ potential u + (Real.log B : WithBot ℝ)
  rw [potential,ite_eq_right hv,potential,ite_eq_right hu.ne',← WithBot.coe_add,WithBot.coe_le_coe]
  rw [add_comm,← Real.log_mul hB.ne' hu.ne']
  exact Real.log_le_log hp he

omit [FiniteDimensional ℂ E] in
theorem generator_bound (hg : ∀ i,AnalyticAt ℂ (g i) x) (hp : ∀ j,AnalyticAt ℂ (p j) x)
    (he : Ideal.span (range (fun i ↦ Oka.germAt (g i) x (hg i))) ≤
      Ideal.span (range (fun j ↦ Oka.germAt (p j) x (hp j)))) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 x,system g y ≤ system p y + (C : WithBot ℝ) := by
  obtain ⟨A,hA,ha⟩ := matrix_of_span hg hp he
  let r := fun y ↦ ∑ i,sumSq (fun j ↦ A i j y)
  have hr : ContinuousAt r x := by
    have ha' (i j) : ContinuousAt (A i j) x := (hA i j).continuousAt
    unfold r sumSq
    fun_prop
  have hb : 0 ≤ r x := Finset.sum_nonneg fun _ _ ↦ sumSq_nonneg _
  refine ⟨Real.log (r x + 1),?_⟩
  filter_upwards [ha,hr.eventually (gt_mem_nhds (lt_add_one (r x)))] with y hy ht
  exact system_le (by linarith : 0 < r x + 1)
    ((matrix_estimate (A := fun i j ↦ A i j y) (u := fun j ↦ p j y) (v := fun i ↦ g i y) hy).trans
      (mul_le_mul_of_nonneg_right ht.le (sumSq_nonneg _)))

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
