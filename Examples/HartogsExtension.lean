import ANNS.ChapterIII.HartogsExtension

noncomputable section
open Set Filter ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Hartogs.Figure
open scoped Topology

example {r s : ℝ} (hr : 0 < r) (hr' : r < 1) (hs : s < 1)
    {f : ℂ × ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (figure r s)) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F bidisc ∧ EqOn F f (figure r s) := by
  obtain ⟨F,hF,he,_⟩ := example_2_147 hr hr' hs hf
  exact ⟨F,hF,he⟩

example {r s : ℝ} (hr : 0 < r) (hr' : r < 1) (hs : s < 1)
    (f : Sec (figureOpen r s)) : Sec bidiscOpen :=
  (example_2_147_sections hr hr' hs).symm f

example {n : ℕ} (hn : 2 ≤ n) {c : H n} {R : ℝ} (hR : 0 < R)
    {K : Set (H n)} (hk : IsCompact K) (hi : K ⊆ euclideanBall c R)
    (hc : IsPreconnected (euclideanBall c R \ K)) {f : H n → ℂ}
    (hf : AnalyticOnNhd ℂ f (euclideanBall c R \ K)) :
    ExtendsUniquely f (euclideanBall c R \ K) (euclideanBall c R) :=
  kugelsatz hn hR hk hi hc hf

example {n : ℕ} (hn : 2 ≤ n) {c : H n} {f : H n → ℂ}
    (hf : ∀ᶠ x in 𝓝[≠] c,AnalyticAt ℂ f x) :
    ∃ G,AnalyticAt ℂ G c ∧ G =ᶠ[𝓝[≠] c] f :=
  removable hn hf
