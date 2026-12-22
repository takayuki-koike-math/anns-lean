module

public import ANNS.ChapterIII.LelongRates
public import ANNS.ChapterIII.RealSubmean
public import ANNS.ChapterI.SubharmonicLog
public import ANNS.ChapterI.SubmeanMaximum

/-! # ANNS III.2.102. Removing a strictly smaller logarithmic pole by harmonic comparison on a disk -/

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

open InnerProductSpace

theorem Rate.strict (h : Rate u x c) (hb : b < c) (M : ℝ) :
    ∀ᶠ y in 𝓝[≠] x,u y < (↑(b * logSqDist x y + M) : WithBot ℝ) := by
  obtain ⟨K,hK⟩ := h
  filter_upwards [hK,eventually_log_lt x ((M-K)/(c-b))] with y hy ht
  refine hy.trans_lt (WithBot.coe_lt_coe.mpr ?_)
  have := (lt_div_iff₀ (sub_pos.mpr hb)).mp ht
  linarith

def offset (b : ℝ) (z : ℂ) : WithBot ℝ :=
  if z = 0 then ⊥ else ↑(-b * Real.log (‖z‖ ^ 2))

theorem offset_subharmonic (b : ℝ) : SubharmonicOn (offset b) {0}ᶜ := by
  have hh (z : ℂ) (hz : z ≠ 0) : HarmonicAt (fun t : ℂ ↦ -b * Real.log (‖t‖ ^ 2)) z :=
    (logSq_harmonic (f := id) analyticAt_id hz).const_smul
  refine of_harmonic_locus isClosed_singleton.isOpen_compl ?_ ?_
  · intro z hz a ha
    rw [offset,ite_eq_right (show z ≠ 0 from hz)] at ha
    obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha)
    have hl := (hh z hz).1.continuousAt.eventually (gt_mem_nhds (WithBot.coe_lt_coe.mp ha))
    filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds] with t ht ht'
    rw [offset,ite_eq_right (show t ≠ 0 from ht)]
    exact WithBot.coe_lt_coe.mpr ht'
  intro z hz _
  exact ⟨_,hh z hz,(eventually_ne_nhds (show z ≠ 0 from hz)).mono fun _ hy ↦ ite_eq_right hy⟩

variable {f : ℂ → WithBot ℝ}

theorem offset_bound {z : ℂ} (hz : z ≠ 0) :
    (f + offset b) z ≤ (M : WithBot ℝ) ↔ f z ≤ (↑(b * Real.log (‖z‖ ^ 2) + M) : WithBot ℝ) := by
  rw [Pi.add_apply,offset,ite_eq_right hz]
  cases f z with
  | bot => simp
  | coe a =>
    rw [← WithBot.coe_add,WithBot.coe_le_coe,WithBot.coe_le_coe]
    constructor <;> intro <;> linarith

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
