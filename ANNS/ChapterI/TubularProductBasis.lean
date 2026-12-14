module

public import ANNS.ChapterI.TubularShrinking
public import Mathlib.Analysis.Normed.Group.Constructions

/-! # Tube hypotheses from actual product neighborhoods, for ANNS I.8.4 -/

@[expose] public section
noncomputable section
open Set Metric

namespace ANNS.TubularRadius

variable {B E C : Type*} [MetricSpace B] [NormedAddCommGroup E]

theorem tube_prod_eq_ball (y : B) (s : ℝ) :
    tube (Prod.fst : B × E → B) (fun z ↦ ‖z.2‖) y s = ball (y,0) s := by
  ext z
  simp only [tube,mem_ofPred_eq,mem_ball,Prod.dist_eq,max_lt_iff,dist_zero_right]

theorem exists_tube_of_local_injective {F : B × E → C} {N : Set (B × E)} (y : B)
    (h : ∃ W : Set (B × E),IsOpen W ∧ (y,0) ∈ W ∧ W ⊆ N ∧ InjOn F W) :
    ∃ s>0,tube Prod.fst (fun z : B × E ↦ ‖z.2‖) y s ⊆ N ∧
      InjOn F (tube Prod.fst (fun z : B × E ↦ ‖z.2‖) y s) := by
  obtain ⟨W,hW,hy,hWN,hinj⟩ := h
  obtain ⟨s,hs,hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds hy)
  refine ⟨s,hs,?_,?_⟩ <;> rw [tube_prod_eq_ball]
  · exact hball.trans hWN
  · exact hinj.mono hball

end ANNS.TubularRadius
