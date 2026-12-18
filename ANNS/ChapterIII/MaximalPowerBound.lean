module

public import ANNS.ChapterIII.OrderProduct

/-! # ANNS III.2.63. A uniform local growth bound from membership in a power of the maximal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

open Asymptotics VanishingOrder
open Oka (HolGerm)
open Oka.HolGerm Oka.Grauert.Cut

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem growth_one {u : HolGerm E} (hu : u ∈ maximal E) :
    u.representative =O[𝓝 (0 : E)] fun v ↦ ‖v‖ := by
  have he : u.representative 0 = 0 :=
    (congrArg (value (V := E)) (germ_eq u)).trans hu
  simpa only [he,sub_zero] using u.representative_analytic.differentiableAt.isBigO_sub.norm_right

theorem growth (u : HolGerm E) (hu : u ∈ maximal E ^ k) :
    u.representative =O[𝓝 (0 : E)] fun v ↦ ‖v‖ ^ k := by
  induction k generalizing u with
  | zero =>
    have h := (u.representative_analytic.continuousAt.tendsto.norm).eventually
      (gt_mem_nhds (lt_add_one ‖u.representative 0‖))
    apply IsBigO.of_bound (‖u.representative 0‖ + 1)
    exact h.mono fun v hv ↦ by simpa using (le_of_lt hv)
  | succ k ih =>
    rw [pow_succ] at hu
    refine Submodule.mul_induction_on hu ?_ ?_
    · intro a ha b hb
      refine ((ih a ha).mul (growth_one hb)).congr' ?_
        (Eventually.of_forall fun v ↦ (pow_succ ‖v‖ k).symm)
      apply Germ.coe_eq.mp
      rw [representative_germ]
      change ((a.representative * b.representative : E → ℂ) : Germ (𝓝 (0 : E)) ℂ) = _
      rw [Germ.coe_mul,representative_germ,representative_germ];rfl
    intro a b ha hb
    refine (ha.add hb).congr' ?_ .rfl
    apply Germ.coe_eq.mp
    rw [representative_germ]
    change ((a.representative + b.representative : E → ℂ) : Germ (𝓝 (0 : E)) ℂ) = _
    rw [Germ.coe_add,representative_germ,representative_germ];rfl

theorem growth_bound {f : E → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ofFun f hf ∈ maximal E ^ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 (0 : E), ‖f v‖ ≤ C * ‖v‖ ^ k := by
  have e : (ofFun f hf).representative =ᶠ[𝓝 0] f :=
    Germ.coe_eq.mp (representative_germ _)
  obtain ⟨C,hC,h'⟩ := ((growth _ h).congr' e .rfl).exists_pos
  exact ⟨C,hC,by simpa using h'.bound⟩

end ANNS.ChapterIII.WeightedIntegral
