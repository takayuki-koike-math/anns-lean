module

public import ANNS.ChapterIII.PerezLocalZerosProduct
public import ANNS.ChapterIII.PerezContourLog

/-! # ANNS v1.2, III.3.27. Argument principle on all sufficiently small exterior levels -/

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
open scoped ENat

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {s : ℝ} {F : ℂ → ℂ} {S : Finset ℂ}

theorem factor_winding (hh : ExteriorHolomorphic K h) (h₀ : 0 ∈ K) (hs : 1 < s)
    (m : ℂ → ℕ) (hS : ∀ x ∈ S, x ∈ K) :
    HasTurns (fun t ↦ ∏ x ∈ S, (h (ringPath s t) - x)^m x) (∑ x ∈ S, m x) := by
  induction S using Finset.induction_on with
  | empty => simpa using constant_turns (one_ne_zero : (1:ℂ) ≠ 0)
  | @insert x S hx ih =>
    have hw := turns_pow (contour_winding hh h₀ hs (hS x (Finset.mem_insert_self x S))) (m x)
    have hv := ih (fun y hy ↦ hS y (Finset.mem_insert_of_mem hy))
    simpa only [Finset.sum_insert hx,Finset.prod_insert hx] using hw.mul hv

theorem argument_principle (hh : ExteriorHolomorphic K h) (hk : IsCompact K) (h₀ : 0 ∈ K)
    (ha : AnalyticOnNhd ℂ F K) (hn : ∀ x ∈ K, analyticOrderAt F x ≠ ⊤)
    (hz : Zeros K F S) :
    ∃ r : ℝ, 1 < r ∧ ∀ s, 1 < s → s < r →
      HasTurns (fun t ↦ F (h (ringPath s t))) (∑ x ∈ S, analyticOrderNatAt F x) := by
  obtain ⟨g,ag,hg,eg⟩ := factor_on ha hn hz
  obtain ⟨U,ho,hsu,au,hu⟩ := unit_open ag hg
  obtain ⟨r,hr,hr'⟩ := small_region hh.toExterior ho hsu
  refine ⟨r,hr,fun s hs sr ↦ ?_⟩
  have hsub := hr' s sr
  have hw := unit_zero hh.toExterior hk hs (au.continuousOn.mono hsub)
    (fun x hx ↦ hu x (hsub hx))
  have hp := factor_winding hh h₀ hs (analyticOrderNatAt F)
    (S := S) (fun x hx ↦ ((hz x).mp hx).1)
  have he : (fun t ↦ F (h (ringPath s t))) =
      (fun t ↦ (∏ x ∈ S, (h (ringPath s t) - x)^analyticOrderNatAt F x) *
        g (h (ringPath s t))) := funext fun _ ↦ eg _
  rw [he]
  exact hp.mul hw

end ANNS.ChapterIII.Dynamics.Perez.Periodic
