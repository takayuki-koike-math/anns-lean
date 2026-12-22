module

public import ANNS.ChapterIII.DiskStrictTests

/-! # ANNS III.2.88. A bounded perturbation detecting the common pole. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.DiskExtension

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open ANNS.ChapterIII ANNS.OneVariable ComplexTangent ComplexGeometry
open Plurisubharmonic Set Filter Function Metric
open scoped Topology ContDiff Classical
open Oka.Second
variable {n m k q : ℕ} {U V Z W K : Set (H n)} {x p : H n} {u v h : H n → ℝ}
    {c b t : ℝ}
open Parametrization Oka.FiniteMap
open Plurisubharmonic.Envelope Poles
variable {f g : H n → WithBot ℝ} {d : H n → ℂ}
open Plurisubharmonic.Strict AnalyticGeometry.Exhaustion
open scoped ComplexConjugate

theorem coe_cut (b : ℝ) (f : H n → WithBot ℝ) (x : H n) :
    (↑(cut b f x) : WithBot ℝ) = max (↑b) (f x) := by
  cases he : f x with
  | bot => simp [cut,he]
  | coe a => rw [cut_coeff he,WithBot.coe_max]

theorem test_cut (ho : IsOpen U) (hf : Psh U f) (b : ℝ) : Tests U (cut b f) := by
  apply Tests.of_psh ho
  apply (((constant U (↑b)).max hf ho)).congr ho
  exact fun z _ => (coe_cut b f z).symm

theorem small_multiple {a d : ℝ} (hd : d < 0) : ∃ t : ℝ, 0 < t ∧ d < t*a := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, d < t*a :=
    (continuousAt_id.mul continuousAt_const).eventually
      (Ioi_mem_nhds (show d < (0:ℝ)*a by simpa using hd))
  exact ((eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0 ∧ d < t*a).exists

theorem penalty (ho : IsOpen U) (hf : Psh U f) (hn : ∀ z ∈ U, f z ≤ 0)
    (hc : c ≤ 0) {a : ℝ} (ha : a < 0) (hx : f x ≠ ⊥) :
    ∃ w : H n → ℝ, Tests U w ∧ a < w x ∧
      (∀ z ∈ U, w z ≤ 0) ∧ ∀ z, f z = ⊥ → w z = c := by
  obtain ⟨s,hs⟩ := WithBot.ne_bot_iff_exists.mp hx
  obtain ⟨t,ht,he⟩ := small_multiple (a := s) ha
  refine ⟨_,test_cut ho (hf.scale_pos ht ho) c,?_,?_,?_⟩
  · rw [cut_coeff (show (scale t ∘ f) x = (↑(t*s) : WithBot ℝ) by
      rw [Function.comp_apply,← hs]; rfl)]
    exact he.trans_le (le_max_right _ _)
  · intro z hz
    apply cut_le.mpr
    refine ⟨hc,?_⟩
    have h := hn z hz
    rw [Function.comp_apply]
    revert h
    cases f z with
    | bot => exact fun _ => bot_le
    | coe a =>
      intro h
      exact WithBot.coe_le_coe.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le
        (WithBot.coe_le_coe.mp h))
  · intro z hz
    simp [cut,hz,scale]

end ANNS.ChapterIII.DiskExtension
