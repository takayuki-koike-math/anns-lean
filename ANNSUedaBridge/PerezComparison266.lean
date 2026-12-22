module

public import ANNSUedaBridge.PerezAngleLimit
public import ANNS.ChapterIII.PerezApproximation

/-! # ANNS III.3.18. Comparison (266) for limits of rotated germs -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {U : Set ℂ} {θ : ℝ} {f : OpenPartialHomeomorph ℂ ℂ}

/-- The common boundary contact prevents the diameters from collapsing.
The rotations converge on every compact subset of the analytic domain,
so the external angle passes to the filled Hausdorff limit. -/
theorem comparison_266 {β : ℕ → ℝ} {K : ℕ → NonemptyCompacts ℂ} {L : NonemptyCompacts ℂ}
    (hu : Admissible f U) (hβ : Tendsto β atTop (𝓝 θ)) (ht : Tendsto K atTop (𝓝 L))
    (ha : ∀ i, ExternalAngle (rotated f θ (β i)) (K i) (β i))
    (hk : ∀ i, SiegelCompactum (rotated f θ (β i)) (K i))
    (hs : ∀ i, (K i : Set ℂ) ⊆ closure U)
    (hb : ∀ i, ((K i : Set ℂ) ∩ frontier U).Nonempty)
    (hL : SiegelCompactum f (fill L)) (hl : fill L ⊆ closure U) :
    ExternalAngle f (fill L) θ := by
  obtain ⟨M,hM⟩ := hu.bounded.isCompact_closure.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨d,hd,hU⟩ := Metric.isOpen_iff.mp hu.isOpen 0 hu.zero
  have hdiam (i : ℕ) : d ≤ Metric.diam (K i : Set ℂ) := by
    obtain ⟨z,hz,hz'⟩ := hb i
    have he : d ≤ dist z 0 := by
      apply le_of_not_gt
      intro h
      exact hz'.2 (hu.isOpen.interior_eq.symm ▸ hU (mem_ball.mpr h))
    exact he.trans (Metric.dist_le_diam_of_mem (K i).isCompact.isBounded hz (hk i).zero)
  let W := f.source ∩ {x | AnalyticAt ℂ f x}
  have ho : IsOpen W := f.open_source.inter (isOpen_analyticAt ℂ f)
  have hv : closure U ⊆ W := fun x hx => ⟨hu.branches.source hx,hu.branches.regular x hx⟩
  have hf : AnalyticOnNhd ℂ f W := fun _ hx => hx.2
  apply external_angle_limit (F := fun i => rotated f θ (β i)) ht (fun i => (hk i).zero)
    (fun i => (hs i).trans hM) hd hdiam hβ ha hL ho (hl.trans hv) inter_subset_left hf
    (fun i => ⟨(hs i).trans hv,fun _ hx => ⟨hx.1,mem_univ _⟩,
      fun x hx => analyticAt_const.mul (hf x hx),(hk i).invariant⟩)
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro C hC hc
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hf.continuousOn.mono hC)
  have ht' : Tendsto (fun i => ‖multiplier (β i - θ) - 1‖ * B) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_mul] using
      ((tendsto_rotations hβ).sub_const 1).norm.mul_const B
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht'.eventually (gt_mem_nhds hε)] with i hi z hz
  change dist (f z) (multiplier (β i - θ) * f z) < ε
  rw [dist_comm,dist_eq_norm,← sub_one_mul,norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hB z hz) (norm_nonneg _)) hi

/-- For the chart witnessing the external angle, every representative on
an outer annulus has this rotation number. Radial continuity already
determines its restriction to the circle. -/
theorem ExternalAngle.rotation_of_266 {K : Set ℂ} (ha : ExternalAngle f K θ) :
    ∃ h : OpenPartialHomeomorph ℂ ℂ, ExteriorHolomorphic K h ∧
      ∀ (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
        1 < r → Collar.Extends g G →
        (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) →
        unitRotationNumber hg = (θ : AddCircle (1:ℝ)) := by
  obtain ⟨h,a,A,_,s,_,hh,hs,hA,_,he,hn⟩ := ha
  refine ⟨h,hh,?_⟩
  intro g G r hg hr hG he'
  have hga : g = a := by
    apply Homeomorph.ext
    intro y
    apply Subtype.ext
    let p : ℝ → ℂ := fun t => (t:ℂ) * y
    have hp : Tendsto p (𝓝[>] 1) (𝓝 (y:ℂ)) := by
      have hc : Continuous p := by unfold p; fun_prop
      simpa [p] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    rw [← hG.agrees y,← hA.agrees y]
    apply tendsto_nhds_unique ((hG.hol y).continuousAt.tendsto.comp hp)
    apply ((hA.hol y).continuousAt.tendsto.comp hp).congr'
    have hb : ∀ᶠ t : ℝ in 𝓝[>] 1, ‖p t‖ < min r s :=
      hp.norm.eventually (gt_mem_nhds ((Circle.norm_coe y).trans_lt (lt_min hr hs)))
    filter_upwards [self_mem_nhdsWithin,hb] with t ht hu
    change 1 < t at ht
    have hpt : 1 < ‖p t‖ := by
      simpa [p,norm_mul,abs_of_pos (zero_lt_one.trans ht)] using ht
    exact (he _ hpt (lt_min_iff.mp hu).2).trans (he' _ hpt (lt_min_iff.mp hu).1).symm
  subst g
  exact hn

end ANNS.ChapterIII.Dynamics.Perez

