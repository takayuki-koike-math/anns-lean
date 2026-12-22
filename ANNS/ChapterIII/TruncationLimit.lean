module

public import ANNS.ChapterIII.TruncatedFunction

/-! # ANNS III.2.82. Passage from bounded truncations to a locally integrable representative, using I.9.4. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical



variable {X : Type} {h : X → WithBot ℝ} {x : X} {a b : ℝ}

theorem cut_antitone (h : X → WithBot ℝ) (x : X) :
    Antitone (fun n : ℕ ↦ cut (-(n:ℝ)) h x) :=
  fun _ _ e ↦ clip_mono (u := fun _ ↦ h x) (z := 0) (neg_le_neg (Nat.cast_le.mpr e))

theorem cut_eventual (hx : h x ≠ ⊥) :
    ∀ᶠ n : ℕ in atTop, cut (-(n:ℝ)) h x = realValue h x :=
  eventual_clip (u := fun _ ↦ h x) (z := 0) hx

theorem finite_cut (hx : h x ≠ ⊥) (b : ℝ) : realValue h x ≤ cut b h x := by
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp hx
  simp [realValue,cut,← ha]

theorem recover [MeasurableSpace X] {μ : Measure X}
    (hi : ∀ n : ℕ, Integrable (cut (-(n:ℝ)) h) μ)
    (ha : ∀ n : ℕ, a ≤ ∫ x, cut (-(n:ℝ)) h x ∂μ) :
    (∀ᵐ x ∂μ, h x ≠ ⊥) ∧ Integrable (realValue h) μ ∧ a ≤ ∫ x, realValue h x ∂μ := by
  obtain ⟨g,hg,he,hg'⟩ := decreasing_L1 hi (Eventually.of_forall (cut_antitone h)) a ha
  have hn : ∀ᵐ x ∂μ, h x ≠ ⊥ := by
    filter_upwards [he] with x ht
    intro hb
    obtain ⟨n,h₁,h₂⟩ := ((ht.eventually (lt_mem_nhds (sub_one_lt (g x)))).and
      (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1-g x)))).exists
    simp [cut,hb] at h₁
    linarith
  have eq : g =ᵐ[μ] realValue h := by
    filter_upwards [hn,he] with x hx ht
    exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' ((cut_eventual hx).mono fun _ e ↦ e.symm))
  exact ⟨hn,hg.congr eq,hg'.trans_eq (integral_congr_ae eq)⟩

end ANNS.ChapterIII.Plurisubharmonic
