module

public import ANNS.ChapterIII.PerezContourDomain

/-! # ANNS v1.2, III.3.27. A unit near the compactum has winding zero on small outer levels -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ANNS.RootContinuity.Rouche

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {r s : ℝ} {g : ℂ → ℂ}

theorem ring_contour (hh : Exterior K h) (hs : 1 < s) :
    Continuous (fun t ↦ h (ringPath s t)) :=
  h.continuousOn.comp_continuous (ring_continuous s) (fun t ↦ hh.source_iff.mpr (ring_outside hs t))

theorem region_log (hh : Exterior K h) (hk : IsCompact K) (hs : 1 < s)
    (hc : ContinuousOn g (region K h s)) (hn : ∀ x ∈ region K h s, g x ≠ 0) :
    ∃ l : ℂ → ℂ, Continuous l ∧ ∀ x ∈ region K h s, Complex.exp (l x) = g x := by
  have cm : Continuous (g ∘ retract K h s) :=
    hc.comp_continuous (retract_continuous hh hk hs) (retract_maps hh hs)
  obtain ⟨l,hl,he⟩ := Jordan.log_lift 0 cm (fun x ↦ hn _ (retract_maps hh hs x))
  refine ⟨l,hl,fun x hx ↦ ?_⟩
  rw [he,comp_apply]
  rcases hx with e|⟨z,⟨h₁,h₂⟩,rfl⟩
  · rw [retract_on h s e]
  rw [retract_levels hh h₁ h₂]

theorem unit_zero (hh : Exterior K h) (hk : IsCompact K) (hs : 1 < s)
    (hc : ContinuousOn g (region K h s)) (hn : ∀ x ∈ region K h s, g x ≠ 0) :
    HasTurns (fun t ↦ g (h (ringPath s t))) 0 := by
  obtain ⟨l,hl,he⟩ := region_log hh hk hs hc hn
  refine ⟨fun t ↦ l (h (ringPath s t)),hl.comp (ring_contour hh hs),
    by simp only [ring_loop],fun t ↦ ?_⟩
  simp only [Nat.cast_zero,zero_mul,zero_add]
  exact he _ (Or.inr ⟨_,⟨ring_outside hs t,(ring_norm hs t).le⟩,rfl⟩)

theorem small_region (hh : Exterior K h) {U : Set ℂ} (ho : IsOpen U) (hsub : K ⊆ U) :
    ∃ r : ℝ, 1 < r ∧ ∀ s, s < r → region K h s ⊆ U := by
  obtain ⟨d,hd,ha⟩ := hh.outer_collar ho hsub
  refine ⟨d,hd,fun s hs x hx ↦ ?_⟩
  rcases hx with e|⟨z,⟨h₁,h₂⟩,rfl⟩
  · exact hsub e
  exact ha z h₁ (h₂.trans_lt hs)

end ANNS.ChapterIII.Dynamics.Perez.Periodic
