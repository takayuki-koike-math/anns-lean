module

public import ANNS.ChapterI.LelongPoincare

/-! # ANNS III.2.99. Isolated zeros and the harmonic remainder on a possibly disconnected slice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Slicing

open Set Function Filter Topology OneVariable
open InnerProductSpace MeasureTheory Real Metric OneVariable.Radial
open scoped ContDiff Laplacian Classical ENat

variable {f φ : ℂ → ℂ} {S : Finset ℂ} {K : Set ℂ}

theorem zeros_compact (hf : AnalyticOnNhd ℂ f K)
    (hn : ∀ z ∈ K,analyticOrderAt f z ≠ ⊤) (hk : IsCompact K) :
    {z | z ∈ K ∧ f z = 0}.Finite := by
  have hs : {y | f y ≠ 0} ∈ codiscreteWithin K := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro z hz
    exact mem_of_superset ((hf z hz).eventually_eq_zero_or_eventually_ne_zero.resolve_left
      (fun he ↦ hn z hz (analyticOrderAt_eq_top.mpr he))) (fun _ h ↦ Or.inl h)
  exact (hk.finite_sdiff_of_mem_codiscreteWithin hs).subset
    (fun _ h ↦ ⟨h.1,fun h' ↦ h' h.2⟩)

theorem harmonic_remainder (hf : AnalyticOnNhd ℂ f K)
    (hn : ∀ z ∈ K,analyticOrderAt f z ≠ ⊤) (hs : ∀ z ∈ K,f z = 0 → z ∈ S) :
    HarmonicOnNhd (fill (rest f S)) K := by
  intro z hz
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hf z hz).eventually_analyticAt
  obtain ⟨w,hw,hw'⟩ : ∃ w ∈ ball z r, f w ≠ 0 := by
    by_contra! he
    exact hn z hz (analyticOrderAt_eq_top.mpr ((eventually_mem_set.mpr
      (ball_mem_nhds z hr)).mono he))
  exact remove_poles (fun _ hx ↦ hb hx) ((convex_ball z r).isConnected ⟨w,hw⟩)
    hw hw' (mem_ball_self hr) (hs z hz)

theorem split_log (hf : AnalyticOnNhd ℂ f K) (hs : ∀ z ∈ K,f z = 0 → z ∈ S) :
    ∀ᵐ z ∂volume,z ∈ K → log (‖f z‖^2) = fill (rest f S) z + poles f S z := by
  have h : ∀ᵐ z ∂volume,z ∉ S := by
    rw [ae_iff]
    simpa using S.finite_toSet.measure_zero (μ := volume)
  filter_upwards [h] with z hz e
  rw [fill_eq (rest_harmonic (hf z e) hz (mt (hs z e) hz)).1.continuousAt,
    rest,sub_add_cancel]

end ANNS.ChapterIII.Slicing
