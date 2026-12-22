module

public import ANNS.ChapterIII.WeightedOrderZero
public import ANNS.ChapterIII.KernelMonotone

/-! # ANNS III.2.100. Any smooth decreasing approximation and its real-valued limit away from the poles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open scoped BoundedContinuousFunction

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {g r : H n → ℝ}

variable {G : ℕ → H n → ℝ}

structure Descent (U : Opens (H n)) (u : H n → WithBot ℝ) (G : ℕ → H n → ℝ) : Prop where
  differentiable : ∀ j,ContDiffOn ℝ ∞ (G j) U
  psh : ∀ j,Psh U (Plane.ofReal (G j))
  anti : ∀ y ∈ U,Antitone (fun j ↦ G j y)
  inf : EqOn (fun y ↦ ⨅ j,Plane.ofReal (G j) y) u U

theorem local_descent (hu : Psh U u) {x : H n} (hx : x ∈ U) :
    ∃ V : Opens (H n), x ∈ V ∧ V ≤ U ∧ ∃ G, Descent V u G := by
  obtain ⟨S,ho,hs,hi,F,hf,hg,ha,he⟩ := Mollifier.decreasing_approximation hu U.isOpen hx
  exact ⟨⟨S,ho⟩,hs,hi,F,hf,hg,ha,he⟩

variable {y : H n}

theorem Descent.lower (h : Descent U u G) (hy : y ∈ U) (hf : u y ≠ ⊥) (j : ℕ) :
    realValue u y ≤ G j y := by
  obtain ⟨r,hr⟩ := WithBot.ne_bot_iff_exists.mp hf
  have he := h.inf hy
  rw [← hr] at he
  have hc : realValue u y = r := by simp [realValue,← hr]
  rw [hc,← WithBot.coe_le_coe,← he]
  exact ciInf_le (OrderBot.bddBelow _) j

theorem Descent.limit (h : Descent U u G) (hy : y ∈ U) (hf : u y ≠ ⊥) :
    Tendsto (fun j ↦ G j y) atTop (𝓝 (realValue u y)) := by
  refine tendsto_order.mpr ⟨fun r hr ↦ Eventually.of_forall fun j ↦
    hr.trans_le (h.lower hy hf j),fun r hr ↦ ?_⟩
  have he : (realValue u y : WithBot ℝ) = u y := by
    obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp hf
    simp [realValue,← hb]
  change realValue u y < r at hr
  rw [← WithBot.coe_lt_coe,he,← h.inf hy] at hr
  obtain ⟨i,hi⟩ := (ciInf_lt_iff (OrderBot.bddBelow _)).mp hr
  filter_upwards [eventually_ge_atTop i] with j hj
  exact lt_of_le_of_lt (h.anti y hy hj) (WithBot.coe_lt_coe.mp hi)

theorem Descent.bound (h : Descent U u G) (hy : y ∈ U) (hf : u y ≠ ⊥) (j : ℕ) :
    |G j y| ≤ |realValue u y| + |G 0 y| := by
  have hb : G j y ≤ G 0 y := h.anti y hy (Nat.zero_le j)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (realValue u y),h.lower hy hf j,abs_nonneg (G 0 y)],
    by linarith [le_abs_self (G 0 y),abs_nonneg (realValue u y)]⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
