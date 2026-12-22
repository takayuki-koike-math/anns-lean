module

public import ANNS.ChapterIII.SimpleZeroRemainder

/-! # ANNS III.2.103. One-variable subtraction with polar centre allowed -/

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
open scoped Laplacian ENat

variable {f : ℂ → ℂ} {z : ℂ} {w : ℂ → WithBot ℝ} {U : Set ℂ}

def Excess (U : Set ℂ) (f : ℂ → ℂ) (w : ℂ → WithBot ℝ) (b : ℝ) : Prop :=
  ∀ z ∈ U, f z = 0 → analyticOrderAt f z = 1 ∧ ∃ c : ℝ,b < c ∧ Rate w z c

theorem remainder_subharmonic (hu : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    (hw : SubharmonicOn w U) (hb : 0 ≤ b) (he : Excess U f w b) :
    SubharmonicOn (w + offset b ∘ f) U := by
  let V := U ∩ f ⁻¹' ({0}ᶜ : Set ℂ)
  have hV : IsOpen V := hf.continuousOn.isOpen_inter_preimage hu isClosed_singleton.isOpen_compl
  have ha (x) (hx : x ∈ V) :
      HarmonicAt (fun z ↦ -b * Real.log (‖f z‖^2)) x :=
    (logSq_harmonic (hf x hx.1) (show f x ≠ 0 from hx.2)).const_smul
  have ho : SubharmonicOn (offset b ∘ f) V := by
    refine of_harmonic_locus hV ?_ ?_
    · intro x hx y hy
      rw [Function.comp_apply,offset,ite_eq_right (show f x ≠ 0 from hx.2)] at hy
      obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hy)
      have ht := (ha x hx).1.continuousAt.eventually (gt_mem_nhds (WithBot.coe_lt_coe.mp hy))
      filter_upwards [self_mem_nhdsWithin,ht.filter_mono nhdsWithin_le_nhds] with t ht ht'
      rw [Function.comp_apply,offset,ite_eq_right (show f t ≠ 0 from ht.2)]
      exact WithBot.coe_lt_coe.mpr ht'
    intro x hx _
    exact ⟨_,ha x hx,(hV.eventually_mem hx).mono fun y hy ↦
      ite_eq_right (show f y ≠ 0 from hy.2)⟩
  have hs := Slice.sum hV (hw.mono inter_subset_left) ho
  constructor
  · intro x hx y hy
    rw [nhdsWithin_eq_nhds.mpr (hu.mem_nhds hx)]
    by_cases hz : f x = 0
    · obtain ⟨ho,c,hc,hw'⟩ := he x hx hz
      obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hy)
      exact strict_remainder (hf x hx) ho hz hb hc hw' d
    have hm : x ∈ V := ⟨hx,hz⟩
    have h := hs.upper x hm y hy
    rwa [nhdsWithin_eq_nhds.mpr (hV.mem_nhds hm)] at h
  intro x hx
  by_cases hz : f x = 0
  · exact Eventually.of_forall fun _ _ ↦ by simp [hz,offset]
  exact hs.mean x ⟨hx,hz⟩

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
