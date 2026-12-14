module

public import ANNS.ChapterI.FlowSmoothInitial

/-! # Joint Ck regularity on the entire time-flow domain

Initial-time regularity follows from the actual Picard equation. Uniqueness
and a closed-and-open argument propagate it to every time in the original
interval. This proves the positive finite-order version of Lee D.5 used by ANNS.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter Function
open scoped Topology ContDiff

namespace ANNS.LocalFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V W : Set E} {ε η : ℝ} {v : E → E} {φ ψ : ℝ → E → E} {k : ℕ}

/-- Restarting a flow propagates Ck regularity from one time slice. -/
theorem IsTimeFlow.contDiffAt_of_shift
    (hφ : IsTimeFlow v U V ε φ) (hψ : IsTimeFlow v U W η ψ)
    (hv : ContDiffOn ℝ 1 v U) {s t : ℝ} {x : E}
    (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε) (hts : t - s ∈ Ioo (-η) η)
    (hx : x ∈ V) (hsx : φ s x ∈ W)
    (hcψ : ContDiffAt ℝ k (uncurry ψ) (t - s, φ s x))
    (hc : ContDiffAt ℝ k (φ s) x) : ContDiffAt ℝ k (uncurry φ) (t, x) := by
  have htime : ContDiffAt ℝ k (fun z : ℝ × E ↦ z.1 - s) (t, x) :=
    contDiffAt_fst.sub contDiffAt_const
  have hspace : ContDiffAt ℝ k (fun z : ℝ × E ↦ φ s z.2) (t, x) := hc.comp _ contDiffAt_snd
  have hcomp := hcψ.comp (t, x) (htime.prodMk hspace)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht),
    continuousAt_snd.preimage_mem_nhds (hφ.open_domain.mem_nhds hx),
    htime.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hts),
    hspace.continuousAt.preimage_mem_nhds (hψ.open_domain.mem_nhds hsx)] with z hzt hzx hzδ hzW
  exact (hφ.shift_eq hψ hv hs hzt hzδ hzx hzW).symm

/-- Lee D.5, positive finite order: joint regularity at every point of any actual time flow. -/
theorem IsTimeFlow.contDiffAt [CompleteSpace E] [FiniteDimensional ℝ E]
    (hφ : IsTimeFlow v U V ε φ) (hk : 0 < k) (hv : ContDiffOn ℝ k v U)
    {x : E} (hx : x ∈ V) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    ContDiffAt ℝ k (uncurry φ) (t, x) := by
  have hv1 : ContDiffOn ℝ 1 v U := hv.of_le (by exact_mod_cast hk)
  let I := Ioo (-ε) ε
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (-ε) ε).isPreconnected
  let T : Set I := {s | ContDiffAt ℝ k (uncurry φ) (s.val, x)}
  have hclosed : IsClosed T := by
    apply isClosed_of_closure_subset
    intro s hs
    obtain ⟨δ, Z, χ, hxZ, hχ⟩ := exists_timeFlow hφ.open_target hv1 (hφ.mapsTo s.val s.property x hx)
    have hχ0 := hχ.contDiffAt_initial hk hv hxZ
    have hdiff : ContinuousAt (fun q : I ↦ s.val - q.val) s :=
      continuousAt_const.sub continuous_subtypeVal.continuousAt
    have hcurve : ContinuousAt (fun q : I ↦ φ q.val x) s :=
      (hφ.hasDeriv x hx s.val s.property).continuousAt.comp continuous_subtypeVal.continuousAt
    have hpair : Tendsto (fun q : I ↦ (s.val - q.val, φ q.val x)) (𝓝 s) (𝓝 (0, φ s.val x)) := by
      simpa only [ContinuousAt, sub_self] using hdiff.prodMk hcurve
    have hN : {q : I | s.val - q.val ∈ Ioo (-δ) δ ∧ φ q.val x ∈ Z ∧
        ContDiffAt ℝ k (uncurry χ) (s.val - q.val, φ q.val x)} ∈ 𝓝 s := by
      filter_upwards [hdiff.preimage_mem_nhds (by
        rw [sub_self]; exact Ioo_mem_nhds (neg_neg_of_pos hχ.time_pos) hχ.time_pos),
        hcurve.preimage_mem_nhds (hχ.open_domain.mem_nhds hxZ),
        hpair.eventually (hχ0.eventually (by simp))] with q hq1 hq2 hq3
      exact ⟨hq1, hq2, hq3⟩
    obtain ⟨q, hqN, hqT⟩ := mem_closure_iff_nhds.mp hs _ hN
    change ContDiffAt ℝ k (uncurry φ) (q.val, x) at hqT
    have hpair' : ContDiffAt ℝ k (fun y : E ↦ (q.val, y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have hslice : ContDiffAt ℝ k (φ q.val) x := hqT.comp x hpair'
    exact hφ.contDiffAt_of_shift hχ hv1 q.property s.property hqN.1 hx hqN.2.1 hqN.2.2 hslice
  have hopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    exact (continuous_subtypeVal.continuousAt.prodMk continuousAt_const).eventually
      (hs.eventually (by simp))
  have h0 : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos hφ.time_pos, hφ.time_pos⟩
  have hzero : (⟨0, h0⟩ : I) ∈ T := hφ.contDiffAt_initial hk hv hx
  have hT : T = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨0, h0⟩, hzero⟩
  have : (⟨t, ht⟩ : I) ∈ T := by rw [hT]; trivial
  exact this

/-- Joint Ck regularity on the whole original domain; there is no external regularity premise. -/
theorem IsTimeFlow.contDiffOn [CompleteSpace E] [FiniteDimensional ℝ E]
    (hφ : IsTimeFlow v U V ε φ) (hk : 0 < k) (hv : ContDiffOn ℝ k v U) :
    ContDiffOn ℝ k (uncurry φ) (Ioo (-ε) ε ×ˢ V) :=
  fun _ hp ↦ (hφ.contDiffAt hk hv hp.2 hp.1).contDiffWithinAt

end ANNS.LocalFlows
