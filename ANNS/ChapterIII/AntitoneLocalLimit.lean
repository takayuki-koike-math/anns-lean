module

public import ANNS.ChapterIII.MonotoneDistributionSmoothing

/-! # ANNS III.2.118. A decreasing limit with finite mass is integrable almost everywhere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

theorem antitone_limit {F : ℕ → H n → ℝ} (hd : Antitone F) (hc : ∀ j,Continuous (F j))
    (hi : ∀ j,Integrable (F j)) {c : ℝ}
    (ht : Tendsto (fun j ↦ ∫ z,F j z) atTop (𝓝 c)) :
    ∃ f : H n → ℝ, Integrable f ∧
      ∀ᵐ z ∂MeasureTheory.volume,Tendsto (fun j ↦ F j z) atTop (𝓝 (f z)) := by
  let G := fun j z ↦ ENNReal.ofReal (F 0 z - F j z)
  let H := fun z ↦ ⨆ j,G j z
  have hm : Monotone G := fun _ _ h z ↦ ENNReal.ofReal_le_ofReal
    (sub_le_sub_left (hd h z) _)
  have hg (j : ℕ) : Measurable (G j) := ((hc 0).sub (hc j)).measurable.ennreal_ofReal
  have hh : Measurable H := Measurable.iSup hg
  obtain ⟨b,hb⟩ := ht.bddBelow_range
  have hf : (∫⁻ z,H z) ≠ ⊤ := by
    unfold H
    rw [lintegral_iSup hg hm]
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := (∫ z,F 0 z) - b)) (iSup_le fun j ↦ ?_)
    have hp (z) : 0 ≤ F 0 z - F j z := sub_nonneg.mpr (hd (Nat.zero_le j) z)
    have hi' : Integrable (fun z ↦ F 0 z - F j z) := (hi 0).sub (hi j)
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall hp),integral_sub (hi 0) (hi j)]
    exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hb (mem_range_self j)) _)
  have he := (ae_lt_top hh hf).mono fun _ h ↦ h.ne
  refine ⟨fun z ↦ F 0 z - (H z).toReal,(hi 0).sub
    ((integrable_toReal_iff hh.aemeasurable he).mpr hf),?_⟩
  filter_upwards [he] with z hz
  have hh' : Tendsto (fun j ↦ G j z) atTop (𝓝 (H z)) :=
    tendsto_atTop_iSup (fun _ _ h ↦ hm h z)
  have et := (ENNReal.tendsto_toReal hz).comp hh'
  refine (tendsto_const_nhds (x := F 0 z) |>.sub et).congr (fun j ↦ ?_)
  simp only [Function.comp_apply,G,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (hd (Nat.zero_le j) z)),sub_sub_cancel]

end Regularization

end ANNS.ChapterIII.LocalDolbeault
