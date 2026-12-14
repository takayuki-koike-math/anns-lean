module

public import ANNS.Foundations
public import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # Smooth parameter dependence of fixed points

This supplies the implicit-function step towards Lee D.5. It is a general
Banach-space result, not yet a proof that the ODE Picard operator satisfies
the required joint regularity on a suitable open space of curves.
-/

@[expose] public section

open Set Filter Function
open scoped Topology ContDiff NNReal

namespace ANNS.FixedPoint

section Continuity

variable {P E : Type*} [TopologicalSpace P] [MetricSpace E]

/-- A common contraction constant turns pointwise parameter continuity into continuity
of the fixed points. No continuity of the family is assumed in advance. -/
theorem continuousAt_of_contracting {F : P → E → E} {g : P → E} {p : P} {K : ℝ≥0}
    (hc : ∀ q, ContractingWith K (F q)) (he : ∀ q, F q (g q) = g q)
    (hF : ContinuousAt (fun q ↦ F q (g p)) p) : ContinuousAt g p := by
  have hlim : Tendsto (fun q ↦ dist (g p) (F q (g p)) / (1 - (K : ℝ))) (𝓝 p) (𝓝 0) := by
    simpa only [he, dist_self, zero_div] using
      ((show ContinuousAt (fun _ : P ↦ g p) p from continuousAt_const).dist hF).div_const (1 - (K : ℝ))
  have hdist : Tendsto (fun q ↦ dist (g p) (g q)) (𝓝 p) (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦ (hc q).dist_le_of_fixedPoint (g p) (he q)) hlim
  exact tendsto_iff_dist_tendsto_zero.mpr (by simpa only [dist_comm] using hdist)

end Continuity

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A continuous family of fixed points is Ck if its fixed-point equation is Ck
and the vertical derivative of the equation is invertible. -/
theorem contDiffAt_of_equation {k : ℕ∞ω} (hk : k ≠ 0)
    {F : P × E → E} {g : P → E} {p : P}
    (hF : ContDiffAt ℝ k F (p, g p)) (hg : ContinuousAt g p)
    (he : ∀ᶠ q in 𝓝 p, F (q, g q) = g q)
    (hinv : (ContinuousLinearMap.id ℝ E -
      fderiv ℝ F (p, g p) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible) :
    ContDiffAt ℝ k g p := by
  let H : P × E → E := fun z ↦ z.2 - F z
  have hH : ContDiffAt ℝ k H (p, g p) := contDiffAt_snd.sub hF
  have hd : fderiv ℝ H (p, g p) =
      ContinuousLinearMap.snd ℝ P E - fderiv ℝ F (p, g p) := by
    exact (hasFDerivAt_snd.sub (hF.differentiableAt hk).hasFDerivAt).fderiv
  have hi : (fderiv ℝ H (p, g p) ∘L ContinuousLinearMap.inr ℝ P E).IsInvertible := by
    simpa only [hd, ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr] using hinv
  let ψ := hH.implicitFunction hk hi
  have hψ : ContDiffAt ℝ k ψ p := hH.contDiffAt_implicitFunction hk hi
  have he0 : H (p, g p) = 0 := sub_eq_zero.mpr (he.self_of_nhds.symm)
  have hnear := (continuousAt_id.prodMk hg).eventually
    (hH.eventually_apply_eq_iff_implicitFunction hk hi)
  apply hψ.congr_of_eventuallyEq
  filter_upwards [hnear, he] with q hq heq
  exact (hq.mp (by simpa only [H, id_eq, heq, sub_self] using he0.symm)).symm

/-- Neumann's series verifies the vertical invertibility condition for a contraction. -/
theorem id_sub_isInvertible {A : E →L[ℝ] E} (hA : ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ E - A).IsInvertible := by
  have hb := ContinuousLinearMap.isUnit_iff_bijective.mp (isUnit_one_sub_of_norm_lt_one hA)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2), rfl⟩

/-- A vertical derivative of norm less than one suffices for Ck fixed-point dependence. -/
theorem contDiffAt_of_norm_lt_one {k : ℕ∞ω} (hk : k ≠ 0)
    {F : P × E → E} {g : P → E} {p : P}
    (hF : ContDiffAt ℝ k F (p, g p)) (hg : ContinuousAt g p)
    (he : ∀ᶠ q in 𝓝 p, F (q, g q) = g q)
    (hbound : ‖fderiv ℝ F (p, g p) ∘L ContinuousLinearMap.inr ℝ P E‖ < 1) :
    ContDiffAt ℝ k g p :=
  contDiffAt_of_equation hk hF hg he (id_sub_isInvertible hbound)

/-- A uniformly contracting Ck family has Ck fixed points. Both continuity and the
invertibility needed for the implicit-function theorem are proved from contraction. -/
theorem contDiffAt_of_contracting {k : ℕ∞ω} (hk : k ≠ 0)
    {F : P → E → E} {g : P → E} {p : P} {K : ℝ≥0}
    (hc : ∀ q, ContractingWith K (F q)) (he : ∀ q, F q (g q) = g q)
    (hF : ContDiffAt ℝ k (uncurry F) (p, g p)) : ContDiffAt ℝ k g p := by
  have hcont : ContinuousAt (fun q ↦ F q (g p)) p := by
    have hpair : Tendsto (fun q : P ↦ (q, g p)) (𝓝 p) (𝓝 (p, g p)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (show Tendsto (uncurry F) (𝓝 (p, g p)) (𝓝 (F p (g p))) from
      hF.continuousAt).comp hpair
  apply contDiffAt_of_norm_lt_one hk hF (continuousAt_of_contracting hc he hcont)
    (Eventually.of_forall he)
  have hd : fderiv ℝ (F p) (g p) =
      fderiv ℝ (uncurry F) (p, g p) ∘L ContinuousLinearMap.inr ℝ P E := by
    convert ((hF.differentiableAt hk).hasFDerivAt.comp (g p)
      ((hasFDerivAt_const p (g p)).prodMk (hasFDerivAt_id (g p)))).fderiv using 1 <;> rfl
  rw [← hd]
  exact (norm_fderiv_le_of_lipschitz ℝ (hc p).toLipschitzWith).trans_lt
    (by exact_mod_cast (hc p).1)

/-- The actual Banach fixed points form a Ck map; existence is supplied internally. -/
theorem contDiff_fixedPoint {k : ℕ∞ω} (hk : k ≠ 0)
    (F : P → E → E) {K : ℝ≥0} (hc : ∀ p, ContractingWith K (F p))
    (hF : ContDiff ℝ k (uncurry F)) :
    ContDiff ℝ k (fun p ↦ ContractingWith.fixedPoint (F p) (hc p)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  exact contDiffAt_of_contracting hk hc (fun q ↦ (hc q).fixedPoint_isFixedPt)
    hF.contDiffAt

end ANNS.FixedPoint
