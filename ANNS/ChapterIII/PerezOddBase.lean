module

public import ANNS.ChapterIII.PerezOmitted
public import ANNS.ChapterIII.RiemannMapSquare
public import Mathlib.Analysis.Convex.Contractible

/-! # ANNS III.3.22. Odd univalent maps for the coefficient estimate

For a point a of the omitted set let A be the regular part at infinity and
c = A(0). A normalized analytic square root B of (A(t) − ta)/c on the disk
yields the odd exterior map z B(1/z²). Its first negative coefficient is
(A'(0) − a)/(2c).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {a : ℂ} {B : ℂ → ℂ}

private theorem sq_inside {t : ℂ} (ht : t ∈ ball (0 : ℂ) 1) :
    t ^ 2 ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball, dist_zero_right] at ht ⊢
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) ht two_ne_zero

private theorem sq_outside {z : ℂ} (hz : 1 < ‖z‖) : 1 < ‖z ^ 2‖ := by
  rw [norm_pow]
  exact one_lt_pow₀ hz two_ne_zero

/-- The normalized square root used to construct the odd exterior map. -/
theorem odd_root (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) ∧ B 0 = 1 ∧
      ∀ t, B t ^ 2 = (regularPart h t - t * a) / regularPart h 0 := by
  obtain ⟨hr,hu⟩ := hh.regularPart_unit hk
  let f : ℂ → ℂ := fun t => (regularPart h t - t * a) / regularPart h 0
  have hc := hu 0 (mem_ball_self zero_lt_one)
  have hf : DifferentiableOn ℂ f (ball 0 1) :=
    (hr.sub (differentiableOn_id.mul_const a)).div_const _
  have he : f 0 = 1 := by simp [f, hc]
  have hn (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : f t ≠ 0 := by
    by_cases nt : t = 0
    · rw [nt, he]
      exact one_ne_zero
    rw [mem_ball, dist_zero_right] at ht
    have hi : 1 < ‖t⁻¹‖ := by
      rw [norm_inv]
      exact (one_lt_inv₀ (norm_pos_iff.mpr nt)).mpr ht
    apply div_ne_zero _ hc
    rw [regularPart_eval h nt, ← mul_sub]
    exact mul_ne_zero nt (sub_ne_zero.mpr (fun e => hh.toExterior.avoids hi (e.symm ▸ ha)))
  have h0 : 0 ∉ f '' ball (0 : ℂ) 1 := by
    rintro ⟨t,ht,heq⟩
    exact hn t ht heq
  have hs : IsSimplyConnected (ball (0 : ℂ) 1) := by
    let : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0,mem_ball_self zero_lt_one⟩
    exact inferInstanceAs (SimplyConnectedSpace (ball (0 : ℂ) 1))
  obtain ⟨g,hg,hg2⟩ := Complex.exists_continuousOn_pow_eq hs isOpen_ball hf.continuousOn
    h0 two_ne_zero
  have hd : DifferentiableOn ℂ g (ball 0 1) := fun t ht =>
    (Uniformization.sqrt_diff hg2 (hf.differentiableAt (isOpen_ball.mem_nhds ht))
      (hg.continuousAt (isOpen_ball.mem_nhds ht)) (hn t ht)).differentiableWithinAt
  have hg0 : g 0 ^ 2 = 1 := (hg2 0).trans he
  refine ⟨fun t => g t * g 0, hd.mul_const _, (sq (g 0)).symm.trans hg0, ?_⟩
  intro t
  rw [mul_pow, hg0, mul_one]
  exact hg2 t

/-- The square of the odd map determines the argument of the original map. -/
theorem odd_square (hB : ∀ t, B t ^ 2 = (regularPart h t - t * a) / regularPart h 0)
    {z : ℂ} (nz : z ≠ 0) :
    (z * B (z⁻¹ ^ 2)) ^ 2 = (h (z ^ 2) - a) / regularPart h 0 := by
  rw [mul_pow, hB, inv_pow, regularPart_eval h (inv_ne_zero (pow_ne_zero 2 nz)),
    inv_inv, ← mul_sub, ← mul_div_assoc, mul_inv_cancel_left₀ (pow_ne_zero 2 nz)]

theorem odd_injective (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (ha : a ∈ K)
    (hB : ∀ t, B t ^ 2 = (regularPart h t - t * a) / regularPart h 0) :
    InjOn (fun z : ℂ => z * B (z⁻¹ ^ 2)) {z : ℂ | 1 < ‖z‖} := by
  have hc := (hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one)
  intro x hx y hy he
  have nx := norm_pos_iff.mp (zero_lt_one.trans (show 1 < ‖x‖ from hx))
  have ny := norm_pos_iff.mp (zero_lt_one.trans (show 1 < ‖y‖ from hy))
  have hsq := congrArg (fun z : ℂ => z ^ 2) he
  change (x * B (x⁻¹ ^ 2)) ^ 2 = (y * B (y⁻¹ ^ 2)) ^ 2 at hsq
  rw [odd_square hB nx, odd_square hB ny, div_left_inj₀ hc, sub_left_inj] at hsq
  have heq := h.injOn (hh.toExterior.source_iff.mpr (sq_outside hx))
    (hh.toExterior.source_iff.mpr (sq_outside hy)) hsq
  have hv : h (y ^ 2) - a ≠ 0 :=
    sub_ne_zero.mpr fun e => hh.toExterior.avoids (sq_outside hy) (e.symm ▸ ha)
  have hb : B (y⁻¹ ^ 2) ≠ 0 := by
    intro h0
    apply div_ne_zero hv hc
    rw [← odd_square hB ny, h0, mul_zero, zero_pow two_ne_zero]
  change x * B (x⁻¹ ^ 2) = y * B (y⁻¹ ^ 2) at he
  rw [inv_pow, heq, ← inv_pow] at he
  exact mul_right_cancel₀ hb he

theorem sq_regular (hd : DifferentiableOn ℂ B (ball 0 1)) :
    DifferentiableOn ℂ (fun t : ℂ => B (t ^ 2)) (ball 0 1) :=
  hd.comp (differentiableOn_id.pow 2) (fun _ ht => sq_inside ht)

/-- The first negative Laurent coefficient of z B(1/z²) is B'(0). -/
theorem sq_coefficient (hd : DifferentiableAt ℂ B 0) :
    deriv (dslope (fun t : ℂ => B (t ^ 2)) 0) 0 = deriv B 0 := by
  have hB : HasDerivAt B (deriv B 0) ((0 : ℂ) ^ 2) := by
    simpa using hd.hasDerivAt
  have h0 : deriv (fun t : ℂ => B (t ^ 2)) 0 = 0 := by
    simpa [Function.comp_def] using (hB.comp (h := fun t : ℂ => t ^ 2) 0 ((hasDerivAt_id' (0 : ℂ)).fun_pow 2)).deriv
  apply HasDerivAt.deriv
  apply hasDerivAt_iff_tendsto_slope.mpr
  have hl : Tendsto (fun t : ℂ => dslope B 0 (t ^ 2)) (𝓝 0) (𝓝 (deriv B 0)) := by
    have hsq : Tendsto (fun t : ℂ => t ^ 2) (𝓝 0) (𝓝 0) := by
      simpa [Pi.pow_def] using (continuousAt_id (x := (0 : ℂ))).pow 2 |>.tendsto
    simpa only [Function.comp_def,dslope_same] using
      (continuousAt_dslope_same.mpr hd).tendsto.comp hsq
  apply (hl.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn : t ≠ 0 := ht
  rw [slope_def_field, dslope_same, h0, dslope_of_ne _ (pow_ne_zero 2 hn),
    dslope_of_ne _ hn, slope_def_field, slope_def_field]
  simp only [zero_pow two_ne_zero, sub_zero, div_div, sq]

/-- Differentiating the normalized square-root identity at zero. -/
theorem odd_coefficient (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hd : DifferentiableOn ℂ B (ball 0 1)) (hb : B 0 = 1)
    (hB : ∀ t, B t ^ 2 = (regularPart h t - t * a) / regularPart h 0) :
    2 * deriv B 0 = (deriv (regularPart h) 0 - a) / regularPart h 0 := by
  have hd₀ := hd.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)
  have hr := (hh.regularPart_unit hk).1.differentiableAt (ball_mem_nhds (0 : ℂ) zero_lt_one)
  have left := hd₀.hasDerivAt.fun_pow 2
  have right := (hr.hasDerivAt.sub ((hasDerivAt_id' (0 : ℂ)).mul_const a)).div_const
    (regularPart h 0)
  have he : (fun t => B t ^ 2) =ᶠ[𝓝 0]
      (fun t => (regularPart h t - t * a) / regularPart h 0) := Eventually.of_forall hB
  simpa [hb] using left.unique (right.congr_of_eventuallyEq he)

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
