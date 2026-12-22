module

public import ANNS.ChapterIII.SubharmonicRemainder
public import ANNS.ChapterI.SubharmonicCriterion

/-! # ANNS III.2.103. The real test inequality on an ordinary line via Mini-Exercise I.9.6 -/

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


theorem remainder_laplacian {V : Opens ℂ} (hf : AnalyticOnNhd ℂ f V)
    (hw : SubharmonicOn w V) (hb : 0 ≤ b) (he : Excess V f w b)
    (hg : ∀ᵐ t ∂volume.restrict (V : Set ℂ),f t ≠ 0 ∧ w t ≠ ⊥)
    (φ : OneVariable.RealTest V) (hφ : ∀ t,0 ≤ φ t) :
    0 ≤ ∫ t,(realValue w t - b * Real.log (‖f t‖^2)) * Δ (⇑φ) t := by
  let v := w + offset b ∘ f
  let r := fun t ↦ realValue w t - b * Real.log (‖f t‖^2)
  have hv : SubharmonicOn v V := remainder_subharmonic V.isOpen hf hw hb he
  have ha : v =ᵐ[volume.restrict (V : Set ℂ)] fun t ↦ (r t : WithBot ℝ) := by
    filter_upwards [hg] with t ht
    obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp ht.2
    simp only [v,Pi.add_apply,Function.comp_apply,offset,ite_eq_right ht.1,r,realValue,← ha,
      WithBot.unbotD_coe,← WithBot.coe_add,neg_mul,sub_eq_add_neg]
  have hd : (V : Set ℂ) ⊆ closure {t | v t ≠ ⊥} :=
    dense_finite V.isOpen (ha.mono fun t ht ↦ ht.symm ▸ WithBot.coe_ne_bot)
  have hi : LocallyIntegrableOn (realPart v) (V : Set ℂ) volume := by
    intro t ht
    obtain ⟨W,hw,_,_,hi⟩ := hv.local_disk V.isOpen ht (hd ht)
    exact ⟨W,mem_nhdsWithin_of_mem_nhds hw,hi⟩
  have hr : LocallyIntegrableOn r (V : Set ℂ) volume :=
    by
      apply hi.congr
      filter_upwards [ha] with t ht
      change (v t).unbotD 0 = r t
      rw [ht,WithBot.unbotD_coe]
  exact (semiPositive_iff hr).mp ((mini_exercise_9_6 hr).mp ⟨v,hv,ha⟩) φ hφ

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
