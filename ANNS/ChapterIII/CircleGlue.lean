module

public import ANNS.ChapterIII.CircleComplexify

/-! # Gluing the analytic continuations of a real analytic circle map -/

@[expose] public section

open Function Filter Topology Set Metric

namespace ANNS.ChapterIII.Dynamics.Collar

noncomputable section

/-- A map representing a holomorphic germ on a neighborhood of the circle. -/
structure Extends (g : Circle → Circle) (G : ℂ → ℂ) : Prop where
  hol : ∀ z : Circle, AnalyticAt ℂ G (z:ℂ)
  agrees : ∀ z : Circle, G z = g z

theorem glue {g : Circle → Circle}
    (hl : ∀ z : Circle, ∃ G : ℂ → ℂ,
      AnalyticAt ℂ G (z:ℂ) ∧ ∀ᶠ w : Circle in 𝓝 z, G w = g w) :
    ∃ G : ℂ → ℂ, Extends g G := by
  classical
  choose L hL ha using hl
  have rad (z : Circle) : ∃ r : ℝ, 0 < r ∧
      ∀ w : Circle, dist (w:ℂ) z < r →
        AnalyticAt ℂ (L z) w ∧ L z w = g w := by
    have ht : ∀ᶠ w : Circle in 𝓝 z, AnalyticAt ℂ (L z) w ∧ L z w = g w :=
      ((continuous_subtypeVal.tendsto z).eventually (hL z).eventually_analyticAt).and (ha z)
    obtain ⟨r,hr,hh⟩ := Metric.eventually_nhds_iff.mp ht
    exact ⟨r,hr,fun w hw => hh hw⟩
  choose r hr hw using rad
  let V (z : Circle) := ball (z:ℂ) (r z / 2)
  have hc : IsCompact (Set.range (fun z : Circle => (z:ℂ))) :=
    isCompact_range (show Continuous (fun z : Circle => (z:ℂ)) from continuous_subtypeVal)
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover V (fun z => isOpen_ball) (by
    rintro _ ⟨z,rfl⟩
    exact mem_iUnion.mpr ⟨z,mem_ball_self (half_pos (hr z))⟩)
  have choice (v : ℂ) : ∃ i : Circle,
      v ∈ ⋃ j ∈ I, V j → i ∈ I ∧ v ∈ V i := by
    by_cases h : v ∈ ⋃ j ∈ I, V j
    · obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp h
      exact ⟨i,fun _ => ⟨hi,hv⟩⟩
    exact ⟨1,fun hv => False.elim (h hv)⟩
  choose i hi using choice
  let G (v : ℂ) := L (i v) v
  have he (z : Circle) : G =ᶠ[𝓝 (z:ℂ)] L z := by
    have hmem := (isOpen_biUnion (fun _ _ => isOpen_ball) : IsOpen (⋃ j ∈ I, V j)).mem_nhds
      (hI (show (z:ℂ) ∈ Set.range (fun w : Circle => (w:ℂ)) from ⟨z,rfl⟩))
    have hloc (j : Circle) : ∀ᶠ w in 𝓝 (z:ℂ), w ∈ V j → L j w = L z w := by
      by_cases h : dist (z:ℂ) j < r j
      · have hj : ∀ᶠ w : Circle in 𝓝 z, L j w = g w := by
          have h' : ∀ᶠ w : Circle in 𝓝 z, dist (w:ℂ) j < r j :=
            (continuous_subtypeVal.tendsto z).eventually
              (isOpen_ball.mem_nhds (show (z:ℂ) ∈ ball (j:ℂ) (r j) from h))
          exact h'.mono fun w hv => (hw j w hv).2
        have eg := germ_eq (z := z) (hw j z h).1 (hL z)
          ((hj.and (ha z)).mono fun _ h => h.1.trans h.2.symm)
        exact eg.mono fun _ h _ => h
      · have hz : (z:ℂ) ∈ (closedBall (j:ℂ) (r j / 2))ᶜ := by
          rw [mem_compl_iff, mem_closedBall]
          linarith [hr j]
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w h' hv
        exact False.elim (h' (ball_subset_closedBall hv))
    have hall : ∀ᶠ w in 𝓝 (z:ℂ), ∀ j ∈ I, w ∈ V j → L j w = L z w :=
      (eventually_all_finite I.finite_toSet).mpr (fun j _ => hloc j)
    filter_upwards [hmem,hall] with v hv h
    exact h (i v) (hi v hv).1 (hi v hv).2
  exact ⟨G,fun z => (hL z).congr (he z).symm,fun z =>
    (he z).self_of_nhds.trans (ha z).self_of_nhds⟩

theorem extend {g : Circle → Circle} {f : ℝ → ℝ} (hf : ∀ t, AnalyticAt ℝ f t)
    (h : ∀ t, Circle.exp (2 * Real.pi * f t) = g (Circle.exp (2 * Real.pi * t))) :
    ∃ G : ℂ → ℂ, Extends g G := by
  let c := 2 * Real.pi
  have hc : c ≠ 0 := by unfold c; positivity
  apply glue
  apply local_trace (f := fun t => c * f (t/c))
  · intro t
    exact analyticAt_const.mul ((hf (t/c)).comp (f := fun x : ℝ => x/c) analyticAt_id.div_const)
  · intro t
    have ht : Circle.exp (c * f (t/c)) = g (Circle.exp (c * (t/c))) := h (t/c)
    rwa [mul_div_cancel₀ t hc] at ht

end
end ANNS.ChapterIII.Dynamics.Collar
