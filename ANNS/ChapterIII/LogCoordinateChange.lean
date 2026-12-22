module

public import ANNS.ChapterIII.OptimalLogRate

/-! # ANNS III.2.102. Bounded shifts and O(1) under a local differentiable change of coordinates -/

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

theorem Rate.congr (h : Rate u x c) (he : u =ᶠ[𝓝[≠] x] v) : Rate v x c := by
  obtain ⟨K,hK⟩ := h
  exact ⟨K,(hK.and he).mono fun _ hy ↦ hy.2 ▸ hy.1⟩

theorem congr (he : u =ᶠ[𝓝[≠] x] v) : number u x = number v x := by
  apply congrArg sSup
  exact Set.ext fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ Rate.congr h he,fun h ↦ Rate.congr h he.symm⟩

def Dominated (u v : E → WithBot ℝ) (x : E) : Prop :=
  ∃ M : ℝ,∀ᶠ y in 𝓝[≠] x,u y ≤ v y + (M : WithBot ℝ)

theorem dominated_congr (h : Dominated u v x) (h' : Dominated v u x) :
    number u x = number v x := by
  obtain ⟨_,ha⟩ := h
  obtain ⟨_,hb⟩ := h'
  apply congrArg sSup
  exact Set.ext fun _ ↦ and_congr_right fun _ ↦
    ⟨fun ht ↦ Rate.of_le ht hb,fun ht ↦ Rate.of_le ht ha⟩

theorem continuous_shift {w : E → ℝ} (hw : ContinuousAt w x)
    (he : ∀ᶠ y in 𝓝 x,u y = v y + (w y : WithBot ℝ)) :
    number u x = number v x := by
  apply dominated_congr
  · refine ⟨w x + 1,?_⟩
    have h := he.and (hw.eventually (gt_mem_nhds (show w x < w x + 1 by linarith)))
    filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
    rw [hy.1]
    exact add_le_add_right (WithBot.coe_le_coe.mpr hy.2.le) _
  refine ⟨1 - w x,?_⟩
  have h := he.and (hw.eventually (lt_mem_nhds (show w x - 1 < w x by linarith)))
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
  rw [hy.1,add_assoc,← WithBot.coe_add]
  exact le_add_of_nonneg_right (WithBot.coe_nonneg.mpr (by linarith [hy.2]))

variable [NormedSpace ℂ E] [NormedSpace ℂ F] {f : E → F} {g : F → E}

theorem punctured (hf : DifferentiableAt ℂ f x) (hi : ∀ᶠ y in 𝓝 x,g (f y) = y) :
    Tendsto f (𝓝[≠] x) (𝓝[≠] f x) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨hf.continuousAt.continuousWithinAt,?_⟩
  filter_upwards [hi.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hn
  exact fun e ↦ hn (hy.symm.trans ((congrArg g e).trans hi.self_of_nhds))

theorem log_bound (hf : DifferentiableAt ℂ f x) (hi : ∀ᶠ y in 𝓝 x,g (f y) = y) :
    ∃ B : ℝ,∀ᶠ y in 𝓝[≠] x,logSqDist (f x) (f y) ≤ logSqDist x y + B := by
  obtain ⟨K,hK,h⟩ := hf.isBigO_sub.exists_pos
  refine ⟨Real.log (K ^ 2),?_⟩
  filter_upwards [h.bound.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin,
    (punctured hf hi).eventually self_mem_nhdsWithin] with y hy he he'
  have ht := Real.log_le_log (pow_pos (norm_sub_pos_iff.mpr he') 2)
    (pow_le_pow_left₀ (norm_nonneg _) hy 2)
  rw [mul_pow,Real.log_mul (pow_ne_zero _ hK.ne') (pow_ne_zero _ (norm_sub_pos_iff.mpr he).ne'),
    add_comm] at ht
  exact ht

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
