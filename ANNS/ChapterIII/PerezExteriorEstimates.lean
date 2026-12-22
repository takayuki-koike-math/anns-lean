module

public import ANNS.ChapterIII.PerezExteriorComposition

/-! # ANNS III.3.21. The three one-sided supremum limits -/

@[expose] public section
noncomputable section

open Set Filter Metric
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

/-- Uniform collar estimates imply the real supremum statement, with the
suprema in the formula bounded once the collar is sufficiently thin. -/
theorem collar_supremum {X : Type*} {P : X → Prop} {d q : X → ℝ} {a : ℝ}
    (he : ∀ ε : ℝ, 0 < ε → ∃ b : ℝ, a < b ∧
      ∀ x, P x → d x < b → 0 ≤ q x ∧ q x < ε) :
    Tendsto (fun r : ℝ => sSup (q '' {x | P x ∧ d x < r})) (𝓝[>] a) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb,ht⟩ := he (ε/2) (half_pos hε)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hb)] with r hr
  have hm (y : ℝ) (hy : y ∈ q '' {x | P x ∧ d x < r}) : 0 ≤ y ∧ y < ε/2 := by
    obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hy
    exact ht x hx (hx'.trans hr)
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (Real.sSup_nonneg (fun y hy => (hm y hy).1))]
  exact lt_of_le_of_lt (Real.sSup_le (fun y hy => (hm y hy).2.le) (half_pos hε).le)
    (half_lt_self hε)

variable {K : Set ℂ} {f h : OpenPartialHomeomorph ℂ ℂ}

/-- All three limits of III.3.21, together with the actual domain and range
restrictions for the composition. Holomorphicity of that composition on a
thin annulus is proved in `ExteriorHolomorphic.analytic_annulus`. -/
theorem lemma_3_21 (hh : Exterior K h) (hk : IsCompact K)
    (hn : K.Nonempty) (hs : K ⊆ f.source) (hi : f '' K = K) :
    Tendsto (fun r : ℝ => sSup ((fun z => infDist (h z) K) ''
      {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < r})) (𝓝[>] 1) (𝓝 0) ∧
    Tendsto (fun δ : ℝ => sSup ((fun w => ‖h.symm w‖ - 1) ''
      {w : ℂ | (w ∉ K ∧ 0 < infDist w K) ∧ infDist w K < δ})) (𝓝[>] 0) (𝓝 0) ∧
    (∃ r : ℝ, 1 < r ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r →
      z ∈ h.source ∧ h z ∈ f.source ∧ f (h z) ∈ h.target ∧ 1 < ‖h.symm (f (h z))‖) ∧
    Tendsto (fun r : ℝ => sSup ((fun z => ‖h.symm (f (h z))‖ - 1) ''
      {z : ℂ | 1 < ‖z‖ ∧ ‖z‖ < r})) (𝓝[>] 1) (𝓝 0) := by
  refine ⟨?_,?_,?_,?_⟩
  · apply collar_supremum (d := fun z : ℂ => ‖z‖)
    intro ε hε
    obtain ⟨r,hr,ht⟩ := hh.lemma_3_21_i hn hε
    exact ⟨r,hr,fun z hz hz' => ⟨infDist_nonneg,ht z hz hz'⟩⟩
  · apply collar_supremum (d := fun z : ℂ => infDist z K)
    intro ε hε
    obtain ⟨r,hr,ht⟩ := hh.lemma_3_21_ii hk hn hε
    refine ⟨r,hr,fun w hw hw' => ?_⟩
    obtain ⟨h1,h2⟩ := ht w hw.1 hw'
    exact ⟨sub_nonneg.mpr h1.le,h2⟩
  · obtain ⟨r,hr,ht⟩ := hh.lemma_3_21_iii hk hn hs hi zero_lt_one
    refine ⟨r,hr,fun z hz hz' => ?_⟩
    obtain ⟨h1,h2,h3,h4,_⟩ := ht z hz hz'
    exact ⟨h1,h2,h3,h4⟩
  · apply collar_supremum (d := fun z : ℂ => ‖z‖)
    intro ε hε
    obtain ⟨r,hr,ht⟩ := hh.lemma_3_21_iii hk hn hs hi hε
    refine ⟨r,hr,fun z hz hz' => ?_⟩
    obtain ⟨_,_,_,h1,h2⟩ := ht z hz hz'
    exact ⟨sub_nonneg.mpr h1.le,h2⟩

end ANNS.ChapterIII.Dynamics.Perez