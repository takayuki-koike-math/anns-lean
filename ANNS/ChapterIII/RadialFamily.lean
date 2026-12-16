module

public import Oka.Family
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # ANNS III.1.23–24. Compact families of radial Taylor series -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace T] [CompactSpace T] {u : T → E} {f : E → ℂ}
    {P : FormalMultilinearSeries ℂ E ℂ}

/-- All radial parameters in a neighbourhood of the closed unit disc work at once. -/
theorem radial_family (hu : Continuous u)
    (hf : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t, AnalyticAt ℂ f (z • u t)) :
    ∃ (R : ℝ≥0) (g : ℂ → C(T,ℂ)), 1 < R ∧ AnalyticOnNhd ℂ g (closedBall 0 R) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, ∀ t, g z t = f (z • u t) := by
  let p : ℂ × T → E := fun q ↦ q.1 • u q.2
  have hp : Continuous p := continuous_fst.smul (hu.comp continuous_snd)
  let A := {x | AnalyticAt ℂ f x}
  have ho : IsOpen (p ⁻¹' A) := (isOpen_analyticAt ℂ f).preimage hp
  have hs : closedBall (0 : ℂ) 1 ×ˢ (univ : Set T) ⊆ p ⁻¹' A := by
    exact fun q hq ↦ hf q.1 (by simpa [mem_closedBall] using hq.1) q.2
  obtain ⟨D,B,hD,_,h1,h2,h3⟩ := generalized_tube_lemma (isCompact_closedBall _ _)
    isCompact_univ ho hs
  have h (z : ℂ) (hz : z ∈ D) (t : T) : AnalyticAt ℂ f (z • u t) :=
    h3 (a := (z,t)) ⟨hz,h2 (mem_univ _)⟩
  have hc : ContinuousOn (fun q : ℂ × T ↦ f (q.1 • u q.2)) (D ×ˢ univ) :=
    fun q hq ↦ ((show ContinuousAt f (p q) from (h q.1 hq.1 q.2).continuousAt).comp (hp.continuousAt (x := q))).continuousWithinAt
  obtain ⟨g,hg,he⟩ := Oka.Cauchy.Families.lift (Oka.Cauchy.families ℂ) hD
    (fun z t ↦ f (z • u t)) hc (fun t z hz ↦
      ((h z hz t).differentiableAt.comp z
        (differentiableAt_id.smul_const (u t))).differentiableWithinAt)
  obtain ⟨δ,hδ,hsub⟩ := (isCompact_closedBall _ _).exists_cthickening_subset_open hD h1
  rw [cthickening_closedBall hδ.le (by norm_num)] at hsub
  exact ⟨⟨δ+1,by positivity⟩,g,show (1:ℝ) < δ+1 by linarith,hg.mono hsub,
    fun z hz ↦ he z (hsub hz)⟩

theorem radial_coefficients {R : ℝ≥0} {g : ℂ → C(T,ℂ)}
    (hP : HasFPowerSeriesAt f P 0) (hR : 1 < R)
    (hg : AnalyticOnNhd ℂ g (closedBall 0 R))
    (he : ∀ z ∈ closedBall (0 : ℂ) R, ∀ t, g z t = f (z • u t)) (k : ℕ) (t : T) :
    (cauchyPowerSeries g 0 R k (fun _ ↦ 1)) t = P k (fun _ ↦ u t) := by
  let L := ContinuousLinearMap.toSpanSingleton ℂ (u t)
  let ev : C(T,ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ t
  have hd := hg.differentiableOn.hasFPowerSeriesOnBall (R := R) (by positivity)
  have hp := (ev.comp_hasFPowerSeriesOnBall hd).hasFPowerSeriesAt
  have hq := (show HasFPowerSeriesAt f P (L 0) by rw [map_zero];exact hP).compContinuousLinearMap
  have eq : ∀ᶠ z : ℂ in 𝓝 0, ev (g z) = f (L z) := by
    filter_upwards [closedBall_mem_nhds (0 : ℂ) (show 0 < (R : ℝ) by positivity)]
      with z hz using he z hz t
  have ep := hp.eq_formalMultilinearSeries_of_eventually hq eq
  have r := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ ↦ q k (fun _ ↦ 1)) ep
  change ev _ = P k (fun _ ↦ (1 : ℂ) • u t) at r
  rw [one_smul] at r
  exact r

end ANNS.ChapterIII.PowerSeries
