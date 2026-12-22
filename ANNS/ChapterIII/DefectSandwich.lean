module

public import ANNS.ChapterIII.EnergyCauchySequence

/-! # ANNS III.2.113. A two-index squeeze retaining the energy loss at each fixed stage -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace ANNS.ChapterIII.L2Existence

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

/-- Compare a moving quantity against each fixed stage, then send the fixed
stage to infinity. Uniform convergence of the coefficients is unnecessary. -/
theorem decrement_squeeze {a b : ℕ → ℝ} {r : ℕ → ℕ → ℝ} (M : ℝ)
    (ha : Antitone a) (hn : ∀ i,0 ≤ a i) (hb : ∀ i,0 ≤ b i)
    (hc : ∀ j i,j ≤ i → b i ≤ 2 * r j i + M * (a j - a i))
    (hr : ∀ j,Tendsto (r j) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 0) := by
  have hl := tendsto_atTop_ciInf ha (show BddBelow (Set.range a) from
    ⟨0,forall_mem_range.mpr hn⟩)
  have hz : Tendsto (fun j ↦ 2 * (0 : ℝ) + M * (a j - ⨅ i,a i)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero,add_zero] using
      (tendsto_const_nhds (x := 2 * (0 : ℝ))).add
        ((tendsto_const_nhds (x := M)).mul (hl.sub (tendsto_const_nhds (x := ⨅ i,a i))))
  apply tendsto_order.mpr
  refine ⟨fun d hd ↦ Eventually.of_forall (fun i ↦ hd.trans_le (hb i)),?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := (hz.eventually (gt_mem_nhds hε)).exists
  have ht := ((tendsto_const_nhds (x := (2:ℝ))).mul (hr j)).add
    ((tendsto_const_nhds (x := M)).mul ((tendsto_const_nhds (x := a j)).sub hl))
  filter_upwards [eventually_ge_atTop j,ht.eventually (gt_mem_nhds hj)] with i hi hi'
  exact (hc j i hi).trans_lt hi'

end ANNS.ChapterIII.L2Existence
