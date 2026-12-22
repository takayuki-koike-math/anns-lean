module

public import ANNS.ChapterIII.HartogsShell

/-! # ANNS III.2.147. Continuation from a shell across the missing compact part -/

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

theorem shell_extension {q : E → ℝ} (hq : Continuous q) (hs : s < R)
    (hu : ∀ p : E × ℂ, s < level q p → level q p < R → p ∈ U)
    (hf : AnalyticOnNhd ℂ f U) :
    ∃ g,AnalyticOnNhd ℂ g (sublevel q R) ∧
      ∀ p ∈ sublevel q R,s < q p.1 → g p = f p := by
  let B := rings hq hu
  have h : sublevel q R ⊆ B.disks := rings_full hq hs hu
  refine ⟨B.extend f,(B.analytic hf).mono h,?_⟩
  intro p hp he
  obtain ⟨ρ,hz,hw⟩ := h hp
  apply B.full_fiber hf hz hw
  intro y hy
  apply hu
  · exact he.trans_le (le_add_of_nonneg_right (_root_.sq_nonneg _))
  have ht : q p.1 + ρ^2 < R := hz.2.1
  have hy' : ‖y‖ ≤ ρ := by simpa [mem_closedBall] using hy
  exact lt_of_le_of_lt (show q p.1 + ‖y‖^2 ≤ q p.1 + ρ^2 by gcongr) ht

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {G : V → ℂ} {B W : Set V}

theorem extend_domain (e : (E × ℂ) ≃L[ℂ] V) {q : E → ℝ} (hq : Continuous q)
    (hB : IsOpen B) (hc : IsPreconnected B) (he : ∀ p,e p ∈ B ↔ level q p < R)
    (hW : W ⊆ B) (hd : IsPreconnected W)
    (hs : s < R) (h : ∃ z,s < q z ∧ q z < R)
    (hu : ∀ p : E × ℂ,s < level q p → level q p < R → e p ∈ W)
    (hf : AnalyticOnNhd ℂ G W) :
    ∃ F, AnalyticOnNhd ℂ F B ∧ EqOn F G W ∧
      ∀ H,AnalyticOnNhd ℂ H B → EqOn H G W → EqOn H F B := by
  have hi : AnalyticOnNhd ℂ (G ∘ e) (e ⁻¹' W) :=
    fun p hp => (hf (e p) hp).comp (e.analyticAt p)
  obtain ⟨g,hg,ha⟩ := shell_extension hq hs (U:=e ⁻¹' W) hu hi
  have h' (x : V) (hx : x ∈ B) : e.symm x ∈ sublevel q R :=
    (he _).mp (by rwa [e.apply_symm_apply])
  have hn : AnalyticOnNhd ℂ (g ∘ e.symm) B :=
    fun x hx => (hg _ (h' x hx)).comp (e.symm.analyticAt x)
  obtain ⟨z,hz,ht⟩ := h
  let a := e (z,0)
  have hb : a ∈ B := (he _).mpr (by simpa [level] using ht)
  have hw : a ∈ W := hu _ (by simpa [level] using hz) ((he _).mp hb)
  have hj : g ∘ e.symm =ᶠ[𝓝 a] G := by
    have hm : s < q (e.symm a).1 := by simpa [a] using hz
    filter_upwards [hB.eventually_mem hb,((hq.comp (continuous_fst.comp e.symm.continuous)).continuousAt
      (lt_mem_nhds hm))] with x hx hx'
    exact (ha _ (h' x hx) hx').trans (congrArg G (e.apply_symm_apply x))
  refine ⟨_,hn,(hn.mono hW).eqOn_of_preconnected_of_eventuallyEq hf hd hw hj,?_⟩
  intro H hH hEq
  refine hH.eqOn_of_preconnected_of_eventuallyEq hn hc hb ?_
  have hm : s < q (e.symm a).1 := by simpa [a] using hz
  filter_upwards [hj,hB.eventually_mem hb,
    ((hq.comp (continuous_fst.comp e.symm.continuous)).continuousAt (lt_mem_nhds hm))]
    with x hx hx' hy
  have hq' : s < level q (e.symm x) :=
    lt_of_lt_of_le hy (le_add_of_nonneg_right (_root_.sq_nonneg _))
  have hE := hu _ hq' (h' x hx')
  rw [e.apply_symm_apply] at hE
  exact (hEq hE).trans hx.symm

end ANNS.ChapterIII.Hartogs.Figure