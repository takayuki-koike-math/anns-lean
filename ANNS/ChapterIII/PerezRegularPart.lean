module

public import ANNS.ChapterIII.PerezLaurentUpper
public import ANNS.ChapterIII.RiemannMapInverse
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # ANNS III.3.22. Regularization at infinity for the exterior map

For a compactum containing zero, construct the holomorphic function in (263)
and show that its value at zero is nonzero. No boundary trace is needed.
-/

@[expose] public section
noncomputable section
open Function Filter Set Metric Bornology
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M : ℝ}

def inverted (h : OpenPartialHomeomorph ℂ ℂ) (t : ℂ) : ℂ :=
  if t = 0 then 0 else (h t⁻¹)⁻¹

theorem inverted_zero (h : OpenPartialHomeomorph ℂ ℂ) : inverted h 0 = 0 := by
  simp [inverted]

private theorem exterior_mem (hh : ExteriorHolomorphic K h) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) 1) (nt : t ≠ 0) : t⁻¹ ∈ h.source := by
  rw [mem_ball, dist_zero_right] at ht
  apply hh.toExterior.source_iff.mpr
  rw [norm_inv]
  exact one_lt_inv₀ (norm_pos_iff.mpr nt) |>.mpr ht

private theorem away_zero (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) {t : ℂ}
    (ht : t ∈ ball (0 : ℂ) 1) (nt : t ≠ 0) : h t⁻¹ ≠ 0 := by
  have hm := h.map_source (exterior_mem hh ht nt)
  rw [hh.target] at hm
  exact fun e => hm (e.symm ▸ hk)

theorem inverted_analytic (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) :
    AnalyticOnNhd ℂ (inverted h) (ball 0 1) := by
  have hc : ContinuousAt (inverted h) 0 := by
    rw [continuousAt_iff_punctured_nhds, inverted_zero]
    apply (tendsto_inv₀_cobounded.comp (hh.infinity.comp tendsto_inv₀_nhdsNE_zero)).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (ite_eq_right (show t ≠ 0 from ht)).symm
  apply DifferentiableOn.analyticOnNhd _ isOpen_ball
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds (0 : ℂ) zero_lt_one)).mp
  refine ⟨?_, hc⟩
  rintro t ⟨ht, nt⟩
  have dt : DifferentiableAt ℂ (fun x : ℂ => (h x⁻¹)⁻¹) t :=
    (((hh.regular _ (exterior_mem hh ht nt)).differentiableAt.comp t
      (differentiableAt_id.inv nt))).inv (away_zero hh hk ht nt)
  apply DifferentiableAt.differentiableWithinAt
  apply dt.congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds (show t ≠ 0 from nt)] with x hx
  exact ite_eq_right hx

theorem inverted_inj (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) :
    InjOn (inverted h) (ball 0 1) := by
  have nz (x : ℂ) (hx : x ∈ ball (0 : ℂ) 1) (hn : x ≠ 0) : inverted h x ≠ 0 := by
    rw [inverted, ite_eq_right hn]
    exact inv_ne_zero (away_zero hh hk hx hn)
  intro x hx y hy he
  by_cases nx : x = 0
  · rw [nx, inverted_zero] at he
    exact nx.trans (of_not_not fun ny => nz y hy ny he.symm).symm
  by_cases ny : y = 0
  · rw [ny, inverted_zero] at he
    exact (nz x hx nx he).elim
  rw [inverted, inverted, ite_eq_right nx, ite_eq_right ny, inv_inj] at he
  exact inv_inj.mp (h.injOn (exterior_mem hh hx nx) (exterior_mem hh hy ny) he)

theorem inverted_simple (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) :
    deriv (inverted h) 0 ≠ 0 := by
  have hf := inverted_analytic hh hk
  have hi := inverted_inj hh hk
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hg := hi.leftInvOn_invFunOn
  have ha := Uniformization.analytic_inverse isOpen_ball hf hi hg h0
  have he := ha.differentiableAt.hasDerivAt.comp 0 (hf _ h0).differentiableAt.hasDerivAt
  have eq : HasDerivAt (id : ℂ → ℂ) _ 0 := he.congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem h0).mono fun _ hx => (hg hx).symm)
  exact right_ne_zero_of_mul (eq.unique (hasDerivAt_id (0 : ℂ)) |>.symm ▸ one_ne_zero)

def regularPart (h : OpenPartialHomeomorph ℂ ℂ) (t : ℂ) : ℂ :=
  (dslope (inverted h) 0 t)⁻¹

theorem regularPart_eval (h : OpenPartialHomeomorph ℂ ℂ) {t : ℂ} (nt : t ≠ 0) :
    regularPart h t = t * h t⁻¹ := by
  rw [regularPart, dslope_of_ne _ nt, slope_def_field, inverted_zero,
    inverted, ite_eq_right nt, sub_zero, sub_zero, inv_div, div_eq_mul_inv, inv_inv]

theorem regularPart_unit (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) :
    DifferentiableOn ℂ (regularPart h) (ball 0 1) ∧
    ∀ t ∈ ball (0 : ℂ) 1, regularPart h t ≠ 0 := by
  have dn (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) : dslope (inverted h) 0 t ≠ 0 := by
    by_cases hn : t = 0
    · rw [hn, dslope_same]
      exact inverted_simple hh hk
    rw [dslope_of_ne _ hn, slope_def_field, inverted_zero, inverted, ite_eq_right hn,
      sub_zero, sub_zero]
    exact div_ne_zero (inv_ne_zero (away_zero hh hk ht hn)) hn
  have hd := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr
    (inverted_analytic hh hk).differentiableOn
  exact ⟨hd.inv dn, fun t ht => inv_ne_zero (dn t ht)⟩

theorem growth (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K) (hs : K ⊆ ball 0 M) :
    0 < ‖regularPart h 0‖ ∧ ‖regularPart h 0‖ ≤ M ∧
    ∀ z : ℂ, 1 < ‖z‖ → ‖h z‖ ≤ M * ‖z‖ := by
  obtain ⟨ha,hn⟩ := regularPart_unit hh hk
  have e := fun t (_ : t ∈ ball (0 : ℂ) 1) => @regularPart_eval h t
  exact ⟨norm_pos_iff.mpr (hn 0 (mem_ball_self zero_lt_one)),
    hh.toExterior.disk_bound hs ha e (mem_ball_self zero_lt_one),
    fun _ hz => hh.toExterior.linear_growth hs ha e hz⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
