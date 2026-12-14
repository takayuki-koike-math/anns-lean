module

public import ANNS.ChapterI.SmoothPicard
public import ANNS.ChapterI.FlowContinuation
public import ANNS.ChapterI.LocalSmoothExtension

/-! # Ck initial-value dependence from the Picard equation

The continuous family of actual solution curves is put into the full Banach
space C([0,1],E). The fundamental theorem of calculus proves its Picard
equation; the implicit-function theorem then gives joint Ck regularity.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace ANNS.LocalFlows

open CurveCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {U V : Set E} {ε : ℝ} {φ : ℝ → E → E}

theorem mul_mem_timeInterval {t s : ℝ} (ht : t ∈ Ioo (-ε) ε) (hs : s ∈ Icc (0 : ℝ) 1) :
    t * s ∈ Ioo (-ε) ε := by
  apply abs_lt.mp
  calc
    |t * s| = |t| * s := by rw [abs_mul, abs_of_nonneg hs.1]
    _ ≤ |t| := mul_le_of_le_one_right (abs_nonneg _) hs.2
    _ < ε := abs_lt.mpr ht

/-- The actual rescaled time-flow curve, with a harmless default outside its domain. -/
def rescaledCurve (φ : ℝ → E → E) (p : ℝ × E) : C(UnitInterval, E) :=
  ContinuousMap.mkD (fun s : UnitInterval ↦ φ (p.1 * s) p.2) 0

omit [CompleteSpace E] in
theorem IsTimeFlow.continuous_rescaled {v : E → E} (hφ : IsTimeFlow v U V ε φ)
    {p : ℝ × E} (hp : p ∈ Ioo (-ε) ε ×ˢ V) :
    Continuous (fun s : UnitInterval ↦ φ (p.1 * s) p.2) := by
  apply ContinuousOn.comp_continuous
    (fun t ht ↦ (hφ.hasDeriv p.2 hp.2 t ht).continuousAt.continuousWithinAt)
    (continuous_const.mul continuous_subtypeVal)
  exact fun s ↦ mul_mem_timeInterval hp.1 s.property

omit [CompleteSpace E] in
theorem IsTimeFlow.rescaledCurve_apply {v : E → E} (hφ : IsTimeFlow v U V ε φ)
    {p : ℝ × E} (hp : p ∈ Ioo (-ε) ε ×ˢ V) (s : UnitInterval) :
    rescaledCurve φ p s = φ (p.1 * s) p.2 := by
  rw [rescaledCurve, ContinuousMap.mkD_of_continuous (hφ.continuous_rescaled hp)]
  rfl

theorem IsTimeFlow.continuousOn_rescaledCurve {v : E → E} (hφ : IsTimeFlow v U V ε φ)
    (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (rescaledCurve φ) (Ioo (-ε) ε ×ˢ V) := by
  apply ContinuousMap.continuousOn_mkD_of_uncurry
  exact (hφ.continuousOn hv).comp
    ((continuous_fst.fst.mul continuous_snd.subtypeVal).prodMk continuous_fst.snd).continuousOn
    (fun q hq ↦ ⟨mul_mem_timeInterval hq.1.1 q.2.property, hq.1.2⟩)

/-- The fundamental theorem of calculus identifies the actual flow with a Picard fixed point. -/
theorem IsTimeFlow.picard_rescaledCurve (v : C(E, E)) (hφ : IsTimeFlow v U V ε φ)
    {p : ℝ × E} (hp : p ∈ Ioo (-ε) ε ×ˢ V) :
    picard v (p, rescaledCurve φ p) = rescaledCurve φ p := by
  ext s
  rw [picard_apply, hφ.rescaledCurve_apply hp s]
  have hsub : uIcc (0 : ℝ) (s : ℝ) ⊆ Icc (0 : ℝ) 1 :=
    uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ s.property
  have hd (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) (s : ℝ)) :
      HasDerivAt (fun r ↦ φ (p.1 * r) p.2) (p.1 • v (φ (p.1 * u) p.2)) u := by
    simpa only [Function.comp_def, mul_one] using
      (hφ.hasDeriv p.2 hp.2 (p.1 * u) (mul_mem_timeInterval hp.1 (hsub hu))).scomp u
        ((hasDerivAt_id u).const_mul p.1)
  have hint : IntervalIntegrable (fun u ↦ p.1 • v (φ (p.1 * u) p.2)) volume 0 s := by
    apply ContinuousOn.intervalIntegrable
    exact (v.continuous.comp_continuousOn (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)).const_smul _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  have he : (∫ u in (0 : ℝ)..(s : ℝ), extend (v.comp (rescaledCurve φ p)) u) =
      ∫ u in (0 : ℝ)..(s : ℝ), v (φ (p.1 * u) p.2) := by
    apply intervalIntegral.integral_congr
    intro u hu
    have hu' := hsub hu
    rw [show u = (⟨u, hu'⟩ : UnitInterval).val from rfl, extend_apply]
    exact congrArg v (hφ.rescaledCurve_apply hp ⟨u, hu'⟩)
  rw [he, ← intervalIntegral.integral_smul, hi, mul_zero, hφ.initial p.2 hp.2, add_sub_cancel]

/-- For a globally Ck field, every time flow is jointly Ck near (0,x).
Continuity and the integral fixed-point equation are proved internally. -/
theorem IsTimeFlow.contDiffAt_initial_of_global {k : ℕ} (hk : 0 < k)
    (v : C(E, E)) (hv : ContDiff ℝ k v) (hφ : IsTimeFlow v U V ε φ)
    {x : E} (hx : x ∈ V) : ContDiffAt ℝ k (uncurry φ) (0, x) := by
  have hv1 : ContDiffOn ℝ 1 v U := (hv.of_le (by exact_mod_cast hk)).contDiffOn
  have hN : Ioo (-ε) ε ×ˢ V ∈ 𝓝 (0, x) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hφ.time_pos) hφ.time_pos)
      (hφ.open_domain.mem_nhds hx)
  have hg := contDiffAt_picard_fixedPoints (n := (k : ℕ∞)) (by exact_mod_cast hk.ne') v hv
    ((hφ.continuousOn_rescaledCurve hv1).continuousAt hN)
    (by filter_upwards [hN] with p hp; exact hφ.picard_rescaledCurve v hp)
  have hout := (ContinuousMap.evalCLM ℝ (⟨1, zero_le_one, le_rfl⟩ : UnitInterval)).contDiff.contDiffAt.comp
    (0, x) hg
  apply hout.congr_of_eventuallyEq
  filter_upwards [hN] with p hp
  simpa only [Function.comp_apply, ContinuousMap.evalCLM_apply, mul_one, uncurry] using
    (hφ.rescaledCurve_apply hp (⟨1, zero_le_one, le_rfl⟩ : UnitInterval)).symm

/-- Initial-time joint Ck regularity for the original local Ck vector field.
The global extension and the smaller time-flow domain are constructed in the proof. -/
theorem IsTimeFlow.contDiffAt_initial [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {v : E → E} (hv : ContDiffOn ℝ k v U) (hφ : IsTimeFlow v U V ε φ)
    {x : E} (hx : x ∈ V) : ContDiffAt ℝ k (uncurry φ) (0, x) := by
  obtain ⟨w, hw, he⟩ := LocalCalculus.exists_global_extension (n := (k : ℕ∞))
    hφ.open_target hv (hφ.domain_subset hx)
  obtain ⟨W, hWsub, hWopen, hxW⟩ := mem_nhds_iff.mp he
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by exact_mod_cast hk)
  have hN : Ioo (-ε) ε ×ˢ V ∈ 𝓝 (0, x) :=
    prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hφ.time_pos) hφ.time_pos)
      (hφ.open_domain.mem_nhds hx)
  have hc := (hφ.continuousOn hv1).continuousAt hN
  have hNW : (uncurry φ) ⁻¹' W ∈ 𝓝 (0, x) := hc.preimage_mem_nhds
    (by simpa only [uncurry, hφ.initial x hx] using hWopen.mem_nhds hxW)
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hN hNW)
  have hp {t : ℝ} {y : E} (ht : t ∈ Ioo (-δ) δ) (hy : y ∈ Metric.ball x δ) :
      (t, y) ∈ (Ioo (-ε) ε ×ˢ V) ∩ (uncurry φ) ⁻¹' W := by
    apply hB
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa only [Real.dist_eq, sub_zero] using abs_lt.mpr ht, hy⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hδ, hδ⟩
  have hψ : IsTimeFlow w univ (Metric.ball x δ) δ φ := {
    time_pos := hδ
    open_target := isOpen_univ
    open_domain := Metric.isOpen_ball
    domain_subset := subset_univ _
    initial := fun y hy ↦ hφ.initial y (hp h0 hy).1.2
    mapsTo := fun _ _ _ _ ↦ mem_univ _
    hasDeriv := by
      intro y hy t ht
      have he' : w (φ t y) = v (φ t y) := hWsub (hp ht hy).2
      rw [he']
      exact hφ.hasDeriv y (hp ht hy).1.2 t (hp ht hy).1.1 }
  exact hψ.contDiffAt_initial_of_global hk ⟨w, hw.continuous⟩ hw (Metric.mem_ball_self hδ)

end ANNS.LocalFlows
