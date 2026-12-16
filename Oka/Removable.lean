module

public import Oka.LineExtension

/-! Riemann extension in arbitrary finite dimension by averaging on parallel lines. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Metric Complex Oka.Cauchy
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable {p : V} {d f : V → ℂ} {M : ℝ}

theorem circle_avoiding (hd : AnalyticAt ℂ d p) (hn : ¬ ∀ᶠ z in 𝓝 p, d z = 0)
    (hf : ∀ᶠ z in 𝓝 p, d z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M) :
    ∃ (v : V) (r : ℝ), 0 < r ∧ r < 2 ∧ ∀ᶠ x in 𝓝 p,
      (∀ t ∈ ball (0 : ℂ) 2, AnalyticAt ℂ d (x + t • v) ∧
        (d (x + t • v) ≠ 0 → AnalyticAt ℂ f (x + t • v) ∧ ‖f (x + t • v)‖ ≤ M)) ∧
      (∀ t ∈ sphere (0 : ℂ) r, d (x + t • v) ≠ 0) := by
  obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff_ball.mp (hd.eventually_analyticAt.and hf)
  obtain ⟨q,hq,hne⟩ : ∃ q ∈ ball p (δ/4), d q ≠ 0 := by
    by_contra! h
    exact hn (Filter.mem_of_superset (ball_mem_nhds _ (by positivity : 0 < δ/4)) h)
  let v := q - p
  have hv : ‖v‖ < δ/4 := by rw [← dist_eq_norm]; exact hq
  have hb (x) (hx : x ∈ ball p (δ/2)) (t : ℂ) (ht : t ∈ ball (0 : ℂ) 2) :
      x + t • v ∈ ball p δ := by
    rw [mem_ball,dist_eq_norm,add_sub_right_comm]
    apply (norm_add_le _ _).trans_lt
    rw [norm_smul]
    have hx' : ‖x-p‖ < δ/2 := by rw [← dist_eq_norm]; exact hx
    have ht' := mem_ball_zero_iff.mp ht
    nlinarith [norm_nonneg v]
  let g := fun t : ℂ => d (p + t • v)
  have hg : AnalyticOnNhd ℂ g (ball 0 2) := fun t ht =>
    (hδ' _ (hb _ (mem_ball_self (half_pos hδ)) t ht)).1.comp_of_eq
      (analyticAt_const.add (analyticAt_id.smul analyticAt_const)) rfl
  have hz := (hg 0 (mem_ball_self (by norm_num))).eventually_eq_zero_or_eventually_ne_zero
  have hng : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), g t = 0 := by
    intro e
    have he := hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self (by norm_num)) e (show (1 : ℂ) ∈ ball 0 2 by simp)
    exact hne (by simpa [g,v] using he)
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhdsWithin_iff.mp (hz.resolve_left hng)
  let r := min 1 (ε/2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hε)
  have hr2 : r < 2 := (min_le_left _ _).trans_lt (by norm_num)
  let S := {z : V × ℂ | d (z.1 + z.2 • v) ≠ 0}
  have hsub : {p} ×ˢ sphere (0 : ℂ) r ⊆ interior S := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change x = p at hx
    subst x
    have htr : dist t 0 = r := ht
    have htn : g t ≠ 0 := hε' ⟨show dist t 0 < ε by
      rw [htr]; exact (min_le_right _ _).trans_lt (half_lt_self hε),
      show t ≠ 0 by intro h; simp [h] at htr; linarith⟩
    have hta := (hδ' _ (hb p (mem_ball_self (half_pos hδ)) t (htr.trans_lt hr2))).1
    apply mem_interior_iff_mem_nhds.mpr
    have hc : Continuous (fun z : V × ℂ => z.1 + z.2 • v) := by fun_prop
    exact (hc.tendsto (p,t)).eventually (hta.continuousAt.eventually_ne htn)
  obtain ⟨U,W,ho,_,hu,hw,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) isOpen_interior hsub
  refine ⟨v,r,hr,hr2,?_⟩
  filter_upwards [ho.mem_nhds (hu (mem_singleton p)),ball_mem_nhds p (half_pos hδ)]
    with x hx hx'
  exact ⟨fun t ht => hδ' _ (hb _ hx' _ ht),
    fun t ht => interior_subset (he (show (x,t) ∈ U ×ˢ W from ⟨hx,hw ht⟩))⟩

/-- Locally bounded functions holomorphic off a principal analytic set extend.
Values assigned on the exceptional set do not enter either hypothesis or conclusion. -/
theorem riemann [FiniteDimensional ℂ V] (hd : AnalyticAt ℂ d p)
    (hf : ∀ᶠ z in 𝓝 p, d z ≠ 0 → AnalyticAt ℂ f z ∧ ‖f z‖ ≤ M) :
    ∃ F : V → ℂ, AnalyticAt ℂ F p ∧ ∀ᶠ z in 𝓝 p, d z ≠ 0 → F z = f z := by
  by_cases hn : ∀ᶠ z in 𝓝 p, d z = 0
  · exact ⟨fun _ => 0,analyticAt_const,hn.mono fun _ hz h => (h hz).elim⟩
  obtain ⟨v,r,hr,hr2,he⟩ := circle_avoiding hd hn hf
  obtain ⟨U,hu,ho,hp⟩ := _root_.mem_nhds_iff.mp he
  let S := sphere (0 : ℂ) r
  let a : C(S, ℂ) := ⟨Subtype.val,continuous_subtypeVal⟩
  have hva (x) (hx : x ∈ U) (t : S) : AnalyticAt ℂ f (x + a t • v) :=
    (((hu hx).1 _ ((closedBall_subset_ball hr2) (sphere_subset_closedBall t.property))).2
      ((hu hx).2 _ t.property)).1
  obtain ⟨g,hg,hge⟩ := Families.lift (families V) ho (fun x (t : S) => f (x + a t • v)) (by
    intro z hz
    exact ((hva _ hz.1 z.2).continuousAt.comp_of_eq
      (show ContinuousAt (fun z : V × S => z.1 + a z.2 • v) z by fun_prop) rfl).continuousWithinAt)
    (fun t x hx => ((hva x hx t).comp_of_eq
      (show AnalyticAt ℂ (fun y => y + a t • v) x from analyticAt_id.add analyticAt_const)
      rfl).differentiableAt.differentiableWithinAt)
  let k := 2 * (Real.pi : ℂ) * I
  let L := circleFunctional 0 r hr.le
  let b := Ring.inverse (a - (0 : ℂ) • 1)
  refine ⟨fun x => k⁻¹ * L (b * g x),
    analyticAt_const.mul ((L.analyticAt _).comp_of_eq (analyticAt_const.mul (hg p hp)) rfl), ?_⟩
  filter_upwards [ho.mem_nhds hp] with x hx hdx
  have ha : ∀ t, a t ≠ 0 := fun t => sphere_ne (mem_ball_self hr) t
  have e : L (b * g x) = ∮ t in C(0, r), (t-0)⁻¹ • f (x + t • v) := by
    apply circleFunctional_eq
    intro t ht
    change Ring.inverse (a - (0 : ℂ) • 1) ⟨t,ht⟩ * g x ⟨t,ht⟩ = _
    rw [kernelInverse_apply _ _ ha,hge x hx]
    rfl
  have hl (t : ℂ) : AnalyticAt ℂ (fun u : ℂ => x + u • v) t :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hh := cauchy_off_zeros (d := fun t => d (x + t • v)) (f := fun t => f (x + t • v))
    (M := M) hr hr2 (fun t ht => ((hu hx).1 t ht).1.comp_of_eq (hl t) rfl)
    (by simpa) (hu hx).2 (fun t ht hn =>
      ⟨(((hu hx).1 t ht).2 hn).1.comp_of_eq (hl t) rfl, (((hu hx).1 t ht).2 hn).2⟩)
  have hk : k ≠ 0 := by simp [k, Real.pi_ne_zero, I_ne_zero]
  rw [e,hh,smul_eq_mul,inv_mul_cancel_left₀ hk,zero_smul,add_zero]

end Oka.Extension
