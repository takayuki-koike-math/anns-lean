module

public import ANNSUedaBridge.SmallCyclesSequence

/-! # ANNS III.3.14–15, IV.7.4. Proposition III.3.14 and its local dynamical obstruction. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}


variable {f b : ℂ → ℂ} {c : ℕ → ℂ}

/-- Even an intertwining function with an isolated zero would contradict the cycles. -/
theorem Small.no_coordinate (h : Small f c) (hm : Aperiodic μ)
    (hb : ∀ᶠ w in 𝓝 (0:ℂ), b w = 0 → w = 0) :
    ¬ ∀ᶠ w in 𝓝 (0:ℂ), b (f w) = μ * b w := by
  intro ht
  obtain ⟨k,hk⟩ := (h.within (hb.and ht)).exists
  have he (n : ℕ) : b (f^[n] (c k)) = μ ^ n * b (c k) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',(hk n).2,ih,pow_succ',mul_assoc]
  have hz : b (c k) ≠ 0 := fun e => (h.cycle k).nonzero 0 ((hk 0).1 e)
  have ha := he (minimalPeriod f (c k))
  rw [(isPeriodicPt_minimalPeriod f (c k)).eq] at ha
  exact hm _ (h.cycle k).pos (mul_right_cancel₀ hz (ha.symm.trans (one_mul _).symm))

theorem Small.obstructs (h : Small f c) (G : Germ) (hm : Aperiodic G.multiplier)
    (ha : (G.e : ℂ → ℂ) =ᶠ[𝓝 0] f) : ¬ G.Linearizable := by
  rintro ⟨b,_,hb⟩
  apply h.no_coordinate (b := b.e) hm
    ((b.e.open_source.eventually_mem b.zero).mono fun _ hw => (b.zero_iff hw).mp)
  filter_upwards [hb,ha] with w he he'
  rw [← he',he]

theorem Normalized.germ (h : Normalized P d μ) (hu : ‖μ‖ = 1) :
    ∃ G : Germ, (G.e : ℂ → ℂ) = value P ∧ G.multiplier = μ := by
  have hd : deriv (value P) 0 = μ := (P.hasDerivAt 0).deriv.trans h.tangent
  have ha : AnalyticAt ℂ (value P) 0 := DifferentiableOn.analyticAt (s := univ)
    (fun x _ => (P.hasDerivAt x).differentiableAt.differentiableWithinAt) univ_mem
  obtain ⟨G,he⟩ := Germ.represents ha h.fixed (hd.trans_ne (norm_ne_zero_iff.mp
    (hu.trans_ne one_ne_zero)))
  exact ⟨G,he,by rw [Germ.multiplier,he,hd]⟩

theorem proposition_3_14 (h : Normalized P d μ) (hu : ‖μ‖ = 1)
    (hm : Aperiodic μ) (ha : 1 < A) (hc : Cremer d A μ) :
    (∃ c : ℕ → ℂ, Small (value P) c ∧
      Tendsto (fun k => (periodicOrbit (value P) (c k)).length) atTop atTop) ∧
    ∃ G : Germ, (G.e : ℂ → ℂ) = value P ∧ G.multiplier = μ ∧ ¬ G.Linearizable := by
  obtain ⟨c,hc'⟩ := h.cycles hu hm ha hc
  obtain ⟨G,he,hg⟩ := h.germ hu
  refine ⟨⟨c,hc',?_⟩,G,he,hg,hc'.obstructs G (by rwa [hg]) (EventuallyEq.of_eq he)⟩
  simpa only [periodicOrbit_length] using hc'.periods

end
end ANNS.ChapterIII.SmallCycles
