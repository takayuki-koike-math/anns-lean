module

public import ANNS.ChapterIII.HartogsCore

/-! # ANNS III.2.147. Continuation on the Hartogs figure and uniqueness on the bidisk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 220000

open Complex Set Filter Metric Oka.Cauchy
open scoped Topology Classical
namespace ANNS.ChapterIII.Hartogs.Figure

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set (E × ℂ)} {f : E × ℂ → ℂ} {D : Set E} {p : E × ℂ} {z : E} {w : ℂ}
    {r s R ρ σ : ℝ}

variable {f g : ℂ × ℂ → ℂ}

theorem agrees (hr : 0 < r) (hr' : r < 1) (hs : s < 1)
    (hf : AnalyticOnNhd ℂ f (figure r s)) :
    EqOn ((horizontalBand r s).extend f) f (figure r s) := by
  have h := core hr' hs hf
  have he := ((horizontalBand r s).analytic hf).mono (band_full r hs)
  rintro ⟨z,w⟩ (p|p)
  · exact h p
  have ha := horizontal he (w := w) (fun _ hx => ⟨hx,p.2.1⟩)
  have hb := horizontal hf (w := w) (fun _ hx => Or.inr ⟨hx,p.2⟩)
  refine ha.eqOn_of_preconnected_of_eventuallyEq hb
    (convex_ball _ _).isPreconnected (mem_ball_self one_pos) ?_ p.1
  filter_upwards [isOpen_ball.eventually_mem (mem_ball_self (x := (0:ℂ)) hr)] with x hx
  exact @h (x,w) ⟨hx,p.2.1⟩

theorem unique (hr : 0 < r) (hf : AnalyticOnNhd ℂ f bidisc)
    (hg : AnalyticOnNhd ℂ g bidisc) (h : EqOn f g (figure r s)) : EqOn f g bidisc := by
  have he : EqOn f g (disc r ×ˢ disc 1) := h.mono subset_union_left
  have hu : (0:ℂ × ℂ) ∈ disc r ×ˢ disc 1 := ⟨mem_ball_self hr,mem_ball_self one_pos⟩
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg
    ((convex_ball _ _).prod (convex_ball _ _)).isPreconnected
    (show (0:ℂ × ℂ) ∈ bidisc from ⟨mem_ball_self one_pos,mem_ball_self one_pos⟩)
    (he.eventuallyEq_of_mem ((isOpen_ball.prod isOpen_ball).mem_nhds hu))

/-- The lower bound on s is not needed. Uniqueness is on the bidisk, so
arbitrary choices of the functions outside the open sets do not enter the result. -/
theorem example_2_147 (hr : 0 < r) (hr' : r < 1) (hs : s < 1)
    (hf : AnalyticOnNhd ℂ f (figure r s)) :
    ∃ F : ℂ × ℂ → ℂ, AnalyticOnNhd ℂ F bidisc ∧ EqOn F f (figure r s) ∧
      (∀ (p : ℂ × ℂ) (ρ : ℝ),p.1 ∈ disc 1 → max s ‖p.2‖ < ρ → ρ < 1 → F p = contour f ρ p) ∧
      ∀ g,AnalyticOnNhd ℂ g bidisc → EqOn g f (figure r s) → EqOn g F bidisc := by
  have ha := ((horizontalBand r s).analytic hf).mono (band_full r hs)
  have he := agrees hr hr' hs hf
  exact ⟨_,ha,he,fun _ _ => extension_value hf,
    fun _ hg eg => unique hr hg ha (eg.trans he.symm)⟩

end ANNS.ChapterIII.Hartogs.Figure