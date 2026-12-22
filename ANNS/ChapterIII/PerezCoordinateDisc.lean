module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-! # ANNS III.3.26. Small coordinate discs and full continua -/

@[expose] public section
noncomputable section

open Function Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {e : OpenPartialHomeomorph ℂ ℂ} {K : Set ℂ} {r : ℝ}

/-- A connected set meeting the image of the open disc and not contained
in it also meets the image of its rim. -/
theorem hit_rim (he : closedBall (0 : ℂ) r ⊆ e.source) (hk : IsPreconnected K)
    (hin : (K ∩ e '' ball (0 : ℂ) r).Nonempty) (hout : ¬ K ⊆ e '' ball (0 : ℂ) r) :
    ∃ z : ℂ, ‖z‖ = r ∧ e z ∈ K := by
  have ho := e.isOpen_image_of_subset_source isOpen_ball (ball_subset_closedBall.trans he)
  have hc := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (e.continuousOn.mono he)
  have hs : closure (e '' ball (0 : ℂ) r) ⊆ e '' closedBall 0 r :=
    closure_minimal (image_mono ball_subset_closedBall) hc.isClosed
  by_contra hn
  apply hout
  apply hk.subset_of_closure_inter_subset ho hin
  rintro x ⟨hx, hxK⟩
  obtain ⟨z,hz,rfl⟩ := hs hx
  refine ⟨z, ?_, rfl⟩
  rw [mem_closedBall, dist_zero_right] at hz
  rw [mem_ball, dist_zero_right]
  exact hz.lt_of_ne (fun h => hn ⟨z,h,hxK⟩)

/-- A full compact set containing the whole rim contains the disc. -/
theorem fill_rim (he : closedBall (0 : ℂ) r ⊆ e.source) (hk : IsCompact K)
    (hfull : IsPreconnected Kᶜ) (hrim : ∀ z : ℂ, ‖z‖ = r → e z ∈ K) :
    e '' ball (0 : ℂ) r ⊆ K := by
  have ho : ¬ Kᶜ ⊆ e '' ball (0 : ℂ) r := by
    intro hs
    have hc := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (e.continuousOn.mono he)
    apply (hk.union hc).ne_univ
    refine eq_univ_of_forall (fun x => ?_)
    by_cases hx : x ∈ K
    · exact Or.inl hx
    · exact Or.inr (image_mono ball_subset_closedBall (hs hx))
  intro x hx
  by_contra hn
  obtain ⟨z, hz, h⟩ := hit_rim he hfull ⟨x, hn, hx⟩ ho
  exact h (hrim z hz)

/-- A disc small enough for a prescribed argument, yet with a point of
the nontrivial continuum outside. The radius can be taken arbitrarily small. -/
theorem small_disc (he : (0 : ℂ) ∈ e.source) (hz : e 0 = 0) (hk : K.Nontrivial)
    {P : ℂ → Prop} (hp : ∀ᶠ z in 𝓝 0, P z) :
    ∃ r : ℝ, 0 < r ∧ closedBall (0 : ℂ) r ⊆ e.source ∧
      (∀ z ∈ closedBall (0 : ℂ) r, P z) ∧ ¬ K ⊆ e '' ball (0 : ℂ) r := by
  obtain ⟨x, hx, hx0⟩ := hk.exists_ne 0
  have hh : ∀ᶠ z in 𝓝 (0 : ℂ), e z ≠ x :=
    (e.continuousAt he).eventually_ne (hz.trans_ne hx0.symm)
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (((e.open_source.eventually_mem he).and hp).and hh)
  refine ⟨r, hr, fun _ h => (hb h).1.1, fun _ h => (hb h).1.2, ?_⟩
  intro hs
  obtain ⟨z,hz',h⟩ := hs hx
  exact (hb (ball_subset_closedBall hz')).2 h

end ANNS.ChapterIII.Dynamics.Perez
