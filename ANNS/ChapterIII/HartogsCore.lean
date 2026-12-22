module

public import ANNS.ChapterIII.HartogsBand

/-! # ANNS III.2.147. The Hartogs figure and the value of the extension on every inner disk -/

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

abbrev disc (r : ℝ) := ball (0:ℂ) r

abbrev bidisc := disc 1 ×ˢ disc 1

def figure (r s : ℝ) := (disc r ×ˢ disc 1) ∪ (disc 1 ×ˢ (disc 1 \ closedBall (0:ℂ) s))

theorem figure_open : IsOpen (figure r s) :=
  (isOpen_ball.prod isOpen_ball).union (isOpen_ball.prod (isOpen_ball.sdiff isClosed_closedBall))

theorem subset_bidisc (hr : r < 1) : figure r s ⊆ bidisc := by
  rintro p (h|h)
  · exact ⟨ball_subset_ball hr.le h.1,h.2⟩
  exact ⟨h.1,h.2.1⟩

def horizontalBand (r s : ℝ) : Band (figure r s) where
  cut ρ := {z | z ∈ disc 1 ∧ s < ρ ∧ ρ < 1}
  opened ρ := (show IsOpen (disc 1 ∩ {z : ℂ | s < ρ ∧ ρ < 1}) from isOpen_ball.inter isOpen_const)
  inside ρ _ := by
    rintro ⟨z,w⟩ ⟨⟨hz,hρ,hρ'⟩,hw⟩
    have h : dist w 0 = ρ := hw
    exact Or.inr ⟨hz,show dist w 0 < 1 by rwa [h],fun t => hρ.not_ge (h ▸ t)⟩
  between := by
    rintro ρ σ t z ⟨hz,h,_⟩ ⟨_,_,h'⟩ h₁ h₂
    exact ⟨hz,h.trans_le h₁,h₂.trans_lt h'⟩

theorem band_full (r : ℝ) (hs : s < 1) : bidisc ⊆ (horizontalBand r s).disks := by
  intro p hp
  obtain ⟨ρ,hρ,hρ'⟩ := exists_between (max_lt hs (show dist p.2 0 < 1 from hp.2))
  exact ⟨ρ,⟨hp.1,lt_of_le_of_lt (le_max_left _ _) hρ,hρ'⟩,lt_of_le_of_lt (le_max_right _ _) hρ⟩

variable {f : ℂ × ℂ → ℂ}

/-- The integral in III.2.147 is valid at every permitted radius. -/
theorem extension_value (hf : AnalyticOnNhd ℂ f (figure r s)) {p : ℂ × ℂ}
    (hz : p.1 ∈ disc 1) (hw : max s ‖p.2‖ < ρ) (hρ : ρ < 1) :
    (horizontalBand r s).extend f p = contour f ρ p := by
  obtain ⟨he,ht⟩ := max_lt_iff.mp hw
  exact (horizontalBand r s).extend_eq hf ⟨hz,he,hρ⟩ (by simpa [mem_ball] using ht)

theorem core (hr : r < 1) (hs : s < 1) (hf : AnalyticOnNhd ℂ f (figure r s)) :
    EqOn ((horizontalBand r s).extend f) f (disc r ×ˢ disc 1) := by
  intro p hp
  obtain ⟨ρ,hz,hw⟩ := band_full r hs (subset_bidisc (s:=s) hr (Or.inl hp))
  exact (horizontalBand r s).full_fiber hf hz hw (fun y hy =>
    Or.inl ⟨hp.1,closedBall_subset_ball hz.2.2 hy⟩)

theorem horizontal {S : Set (ℂ × ℂ)} (hf : AnalyticOnNhd ℂ f S)
    (he : ∀ z ∈ disc 1,(z,w) ∈ S) :
    AnalyticOnNhd ℂ (fun z => f (z,w)) (disc 1) :=
  analyticOnNhd_of_differentiableOn isOpen_ball (fun z hz =>
    ((hf _ (he z hz)).differentiableAt.comp z
      (differentiableAt_id.prodMk (differentiableAt_const w))).differentiableWithinAt)

end ANNS.ChapterIII.Hartogs.Figure