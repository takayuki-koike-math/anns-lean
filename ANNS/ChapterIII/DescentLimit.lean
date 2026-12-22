module

public import ANNS.ChapterIII.DescentControl

/-! # Limits of iterates land in the local zero set -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

variable {X : Type} [MetricSpace X] {a : X} {U : Set X} {ρ : X → ℝ} {T : X → X}

namespace Control
variable {r : ℝ} (h : Control a U ρ T) (hr : closedBall a r ⊆ U)
include h hr

theorem cauchy {x : X} (hx : x ∈ U) (hb : x ∈ basin a ρ r) :
    CauchySeq (fun n => T^[n] x) := by
  let f := fun n => ρ (T^[n] x)
  have ha : Antitone f := by
    intro m n hmn
    exact (le_add_of_nonneg_left dist_nonneg).trans (h.dist_iterates hr hx hb hmn)
  have hk : BddBelow (range f) := ⟨0,by rintro _ ⟨n,rfl⟩;exact h.pos _⟩
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨m,hm⟩ := ((tendsto_atTop_ciInf ha hk).eventually
    (gt_mem_nhds (show (⨅ i, f i) < (⨅ i, f i) + ε from lt_add_of_pos_right _ hε))).exists
  refine ⟨m,fun n hn => ?_⟩
  change f m < _ at hm
  have ht : dist (T^[n] x) (T^[m] x) + f n ≤ f m := h.dist_iterates hr hx hb hn
  linarith [ciInf_le hk n]

theorem limit [CompleteSpace X] {x : X} (hx : x ∈ U) (hb : x ∈ basin a ρ r) :
    ∃ p ∈ U,Tendsto (fun n => T^[n] x) atTop (𝓝 p) ∧ ρ p = 0 ∧
      ∀ m,dist p (T^[m] x) ≤ ρ (T^[m] x) := by
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete (h.cauchy hr hx hb)
  have hu : p ∈ U := by
    apply hr
    apply isClosed_closedBall.mem_of_tendsto hp
    refine Eventually.of_forall fun n => ?_
    have ht : dist (T^[n] x) a + ρ (T^[n] x) < r := (h.iterate hr hx hb n).2
    exact mem_closedBall.mpr ((le_add_of_nonneg_right (h.pos _)).trans ht.le)
  have he : T p = p := by
    apply tendsto_nhds_unique ((h.step _ hu).tendsto.comp hp)
    simpa only [Function.comp_def,iterate_succ_apply'] using hp.comp (tendsto_add_atTop_nat 1)
  refine ⟨p,hu,hp,(h.fixed _ hu).mp he,?_⟩
  intro m
  apply le_of_tendsto (hp.dist (tendsto_const_nhds (x:=T^[m] x)))
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (le_add_of_nonneg_right (h.pos _)).trans (h.dist_iterates hr hx hb hn)

end Control

end ANNS.ChapterIII.Descent
