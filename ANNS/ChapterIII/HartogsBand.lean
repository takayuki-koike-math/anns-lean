module

public import ANNS.ChapterIII.HartogsAnnulus

/-! # ANNS III.2.147. Gluing local Cauchy integrals when the admissible radii vary -/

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

/-- A family of circles inside U. The permitted radii above one point form an interval. -/
structure Band (U : Set (E × ℂ)) where
  cut : ℝ → Set E
  opened : ∀ ρ,IsOpen (cut ρ)
  inside : ∀ ρ,0 < ρ → (cut ρ ×ˢ sphere (0:ℂ) ρ) ⊆ U
  between : ∀ {r s t : ℝ} {z : E},z ∈ cut r → z ∈ cut s → r ≤ t → t ≤ s → z ∈ cut t

namespace Band
variable (B : Band U)

def disks := {p : E × ℂ | ∃ ρ,p.1 ∈ B.cut ρ ∧ p.2 ∈ ball (0:ℂ) ρ}

def extend (f : E × ℂ → ℂ) (p : E × ℂ) :=
  if hp : p ∈ B.disks then contour f (Classical.choose hp) p else 0

omit [FiniteDimensional ℂ E] in
theorem independent_le (hf : AnalyticOnNhd ℂ f U) (hz : p.1 ∈ B.cut ρ) (hw : p.2 ∈ ball 0 ρ)
    (hz' : p.1 ∈ B.cut σ) (hle : ρ ≤ σ) : contour f σ p = contour f ρ p := by
  refine annulus hw hle (fun y h h' => hf _ (B.inside ‖y‖ ?_ ?_))
  · exact (lt_of_le_of_lt dist_nonneg (show dist p.2 0 < ρ from hw)).trans_le h
  exact ⟨B.between hz hz' h h',by simp⟩

omit [FiniteDimensional ℂ E] in
theorem extend_eq (hf : AnalyticOnNhd ℂ f U)
    (hz : p.1 ∈ B.cut ρ) (hw : p.2 ∈ ball 0 ρ) : B.extend f p = contour f ρ p := by
  have hp : p ∈ B.disks := ⟨ρ,hz,hw⟩
  rw [extend,dite_eq_left hp]
  obtain ⟨ht,hm⟩ := Classical.choose_spec hp
  rcases le_total ρ (Classical.choose hp) with h|h
  · exact B.independent_le hf hz hw ht h
  exact (B.independent_le hf ht hm hz h).symm

theorem analytic (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (B.extend f) B.disks := by
  rintro p ⟨ρ,hz,hw⟩
  have hr : 0 < ρ := lt_of_le_of_lt dist_nonneg (show dist p.2 0 < ρ from hw)
  have hp : p ∈ B.cut ρ ×ˢ ball 0 ρ := ⟨hz,hw⟩
  apply (contour_analytic hr (B.opened ρ) (hf.mono (B.inside ρ hr)) p hp).congr
  filter_upwards [((B.opened ρ).prod isOpen_ball).eventually_mem hp] with q hq
  exact (B.extend_eq hf hq.1 hq.2).symm

omit [FiniteDimensional ℂ E] in
theorem full_fiber (hf : AnalyticOnNhd ℂ f U) (hz : p.1 ∈ B.cut ρ)
    (hw : p.2 ∈ ball 0 ρ) (he : ∀ y ∈ closedBall (0:ℂ) ρ,(p.1,y) ∈ U) :
    B.extend f p = f p :=
  (B.extend_eq hf hz hw).trans (cauchy hw (fun y hy => hf _ (he y hy)))

end Band

end ANNS.ChapterIII.Hartogs.Figure