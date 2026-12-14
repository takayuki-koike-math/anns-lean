module

public import ANNS.ChapterI.FlowContinuity

/-! # Joint continuity of an arbitrary time flow on its entire domain

Local jointly continuous Picard flows propagate continuity in the initial
point. The set of good times is closed and open in the connected interval.
Uniqueness then gives joint continuity at every time. No Lee D.5 premise is used.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Metric Filter Function
open scoped Topology NNReal ContDiff

namespace ANNS.LocalFlows

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U V W : Set E} {ε η : ℝ} {v : E → E} {φ ψ : ℝ → E → E}

/-- A different local flow may be restarted at any intermediate point of a time flow. -/
theorem IsTimeFlow.shift_eq (hφ : IsTimeFlow v U V ε φ) (hψ : IsTimeFlow v U W η ψ)
    (hv : ContDiffOn ℝ 1 v U) {s t : ℝ} {x : E}
    (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε) (hts : t - s ∈ Ioo (-η) η)
    (hx : x ∈ V) (hsx : φ s x ∈ W) : ψ (t - s) (φ s x) = φ t x := by
  let lo := max (-η) (-ε - s)
  let hi := min η (ε - s)
  have h0 : (0 : ℝ) ∈ Ioo lo hi := by
    dsimp [lo, hi]
    exact ⟨max_lt (neg_neg_of_pos hψ.time_pos) (by linarith [hs.1]),
      lt_min hψ.time_pos (by linarith [hs.2])⟩
  have hts' : t - s ∈ Ioo lo hi := by
    dsimp [lo, hi]
    exact ⟨max_lt hts.1 (by linarith [ht.1]), lt_min hts.2 (by linarith [ht.2])⟩
  have hpart (u : ℝ) (hu : u ∈ Ioo lo hi) :
      u ∈ Ioo (-η) η ∧ s + u ∈ Ioo (-ε) ε := by
    dsimp [lo, hi] at hu
    refine ⟨⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have h1 := (le_max_right _ _).trans_lt hu.1
    have h2 := hu.2.trans_le (min_le_right _ _)
    constructor <;> linarith
  have he := eqOn_of_eq hφ.open_target hv isOpen_Ioo (convex_Ioo lo hi).isPreconnected
    (γ := fun u ↦ ψ u (φ s x)) (η := fun u ↦ φ (s + u) x)
    (fun u hu ↦ ⟨hψ.mapsTo u (hpart u hu).1 _ hsx, hψ.hasDeriv _ hsx u (hpart u hu).1⟩)
    (fun u hu ↦ ⟨hφ.mapsTo (s + u) (hpart u hu).2 x hx, by
      simpa only [one_smul, Function.comp_def, id_eq] using
        (hφ.hasDeriv x hx (s + u) (hpart u hu).2).scomp u ((hasDerivAt_id u).const_add s)⟩)
    h0 (by simpa using hψ.initial (φ s x) hsx)
  simpa only [add_sub_cancel] using he hts'

/-- Jointly continuous local flows propagate continuity of a fixed-time map. -/
theorem IsTimeFlow.continuousAt_slice_of_shift
    (hφ : IsTimeFlow v U V ε φ) (hψ : IsTimeFlow v U W η ψ)
    (hv : ContDiffOn ℝ 1 v U) (hcψ : ContinuousOn (uncurry ψ) (Ioo (-η) η ×ˢ W))
    {s t : ℝ} {x : E} (hs : s ∈ Ioo (-ε) ε) (ht : t ∈ Ioo (-ε) ε)
    (hts : t - s ∈ Ioo (-η) η) (hx : x ∈ V) (hsx : φ s x ∈ W)
    (hc : ContinuousAt (φ s) x) : ContinuousAt (φ t) x := by
  have hψc := hcψ.continuousAt (prod_mem_nhds
    (isOpen_Ioo.mem_nhds hts) (hψ.open_domain.mem_nhds hsx))
  have hcomp : ContinuousAt (fun y ↦ ψ (t - s) (φ s y)) x :=
    (show Tendsto (uncurry ψ) (𝓝 (t - s, φ s x)) (𝓝 (ψ (t - s) (φ s x))) from hψc).comp
      (show Tendsto (fun y ↦ (t - s, φ s y)) (𝓝 x) (𝓝 (t - s, φ s x)) from
        continuousAt_const.prodMk hc)
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [hφ.open_domain.mem_nhds hx,
    hc.preimage_mem_nhds (hψ.open_domain.mem_nhds hsx)] with y hy hsy
  exact (hφ.shift_eq hψ hv hs ht hts hy hsy).symm

/-- Continuity in the initial point at every time, obtained by connected continuation. -/
theorem IsTimeFlow.continuousAt_slice [CompleteSpace E]
    (hφ : IsTimeFlow v U V ε φ) (hv : ContDiffOn ℝ 1 v U)
    {x : E} (hx : x ∈ V) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : ContinuousAt (φ t) x := by
  let I := Ioo (-ε) ε
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp (convex_Ioo (-ε) ε).isPreconnected
  let T : Set I := {s | ContinuousAt (φ s.val) x}
  have localFlow (s : I) := exists_continuous_timeFlow hφ.open_target hv
    (hφ.mapsTo s.val s.property x hx)
  have hclosed : IsClosed T := by
    apply isClosed_of_closure_subset
    intro s hs
    obtain ⟨δ, Z, χ, hxZ, hχ, hcχ⟩ := localFlow s
    have hdiff : ContinuousAt (fun q : I ↦ s.val - q.val) s :=
      continuousAt_const.sub continuous_subtypeVal.continuousAt
    have hcurve : ContinuousAt (fun q : I ↦ φ q.val x) s :=
      (hφ.hasDeriv x hx s.val s.property).continuousAt.comp continuous_subtypeVal.continuousAt
    have hN : {q : I | s.val - q.val ∈ Ioo (-δ) δ ∧ φ q.val x ∈ Z} ∈ 𝓝 s := by
      change {q : I | s.val - q.val ∈ Ioo (-δ) δ} ∩ {q : I | φ q.val x ∈ Z} ∈ 𝓝 s
      apply inter_mem
      · exact hdiff.preimage_mem_nhds (by
          rw [sub_self]
          exact Ioo_mem_nhds (neg_neg_of_pos hχ.time_pos) hχ.time_pos)
      · exact hcurve.preimage_mem_nhds (hχ.open_domain.mem_nhds hxZ)
    obtain ⟨q, hqN, hqT⟩ := mem_closure_iff_nhds.mp hs _ hN
    exact hφ.continuousAt_slice_of_shift hχ hv hcχ q.property s.property hqN.1 hx hqN.2 hqT
  have hopen : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨δ, Z, χ, hxZ, hχ, hcχ⟩ := localFlow s
    have hdiff : ContinuousAt (fun q : I ↦ q.val - s.val) s :=
      continuous_subtypeVal.continuousAt.sub continuousAt_const
    have hN : {q : I | q.val - s.val ∈ Ioo (-δ) δ} ∈ 𝓝 s :=
      hdiff.preimage_mem_nhds (by
        rw [sub_self]
        exact Ioo_mem_nhds (neg_neg_of_pos hχ.time_pos) hχ.time_pos)
    apply mem_of_superset hN
    intro q hq
    exact hφ.continuousAt_slice_of_shift hχ hv hcχ s.property q.property hq hx hxZ hs
  have h0 : (0 : ℝ) ∈ I := ⟨neg_neg_of_pos hφ.time_pos, hφ.time_pos⟩
  have hzero : (⟨0, h0⟩ : I) ∈ T := by
    apply continuousAt_id.congr_of_eventuallyEq
    filter_upwards [hφ.open_domain.mem_nhds hx] with y hy
    exact hφ.initial y hy
  have hT : T = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨⟨0, h0⟩, hzero⟩
  have : (⟨t, ht⟩ : I) ∈ T := by rw [hT]; trivial
  exact this

/-- Joint continuity on the full open time/initial-point domain, without Lee D.5. -/
theorem IsTimeFlow.continuousOn [CompleteSpace E]
    (hφ : IsTimeFlow v U V ε φ) (hv : ContDiffOn ℝ 1 v U) :
    ContinuousOn (uncurry φ) (Ioo (-ε) ε ×ˢ V) := by
  rintro ⟨t, x⟩ ⟨ht, hx⟩
  obtain ⟨δ, Z, χ, hxZ, hχ, hcχ⟩ :=
    exists_continuous_timeFlow hφ.open_target hv (hφ.mapsTo t ht x hx)
  have hslice := hφ.continuousAt_slice hv hx ht
  have hψc : ContinuousAt (uncurry χ) (0, φ t x) := hcχ.continuousAt (prod_mem_nhds
    (Ioo_mem_nhds (neg_neg_of_pos hχ.time_pos) hχ.time_pos) (hχ.open_domain.mem_nhds hxZ))
  have htime : ContinuousAt (fun z : ℝ × E ↦ z.1 - t) (t, x) :=
    continuousAt_fst.sub continuousAt_const
  have hspace : ContinuousAt (fun z : ℝ × E ↦ φ t z.2) (t, x) := hslice.comp continuousAt_snd
  have hc : ContinuousAt (fun z : ℝ × E ↦ χ (z.1 - t) (φ t z.2)) (t, x) := by
    have hp : Tendsto (fun z : ℝ × E ↦ (z.1 - t, φ t z.2)) (𝓝 (t, x)) (𝓝 (0, φ t x)) := by
      simpa only [ContinuousAt, sub_self] using htime.prodMk hspace
    unfold ContinuousAt
    dsimp only
    rw [sub_self]
    exact (show Tendsto (uncurry χ) (𝓝 (0, φ t x)) (𝓝 (χ 0 (φ t x))) from hψc).comp hp
  have hδ : {z : ℝ × E | z.1 - t ∈ Ioo (-δ) δ} ∈ 𝓝 (t, x) :=
    htime.preimage_mem_nhds (by
      rw [sub_self]
      exact Ioo_mem_nhds (neg_neg_of_pos hχ.time_pos) hχ.time_pos)
  apply ContinuousAt.continuousWithinAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht),
    continuousAt_snd.preimage_mem_nhds (hφ.open_domain.mem_nhds hx),
    hδ,
    hspace.preimage_mem_nhds (hχ.open_domain.mem_nhds hxZ)] with z hzt hzx hzδ hzZ
  exact (hφ.shift_eq hχ hv ht hzt hzδ hzx hzZ).symm

end ANNS.LocalFlows
