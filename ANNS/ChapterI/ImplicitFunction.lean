module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Tactic

/-! # ANNS Mini-Exercise I.4.5: a local implicit function

The mathlib implicit-function theorem is built on its inverse-function proof
in `InverseFunctionTheorem.ApproximatesLinearOn`, which constructs the inverse
by the Banach contraction argument. We supply the scalar nonzero-partial
criterion and extract the actual product neighborhoods in the exercise.
The resulting function is C1, stronger than the requested continuity.
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace ANNS.ImplicitFunction

theorem isInvertible_real_of_apply_one_ne_zero (T : ℝ →L[ℝ] ℝ) (h : T 1 ≠ 0) :
    T.IsInvertible := by
  have hT (x : ℝ) : T x = x * T 1 := by simpa using T.map_smul x (1 : ℝ)
  have hb : Function.Bijective T := by
    constructor
    · intro x y hxy
      rw [hT x, hT y] at hxy
      exact mul_right_cancel₀ h hxy
    · intro y
      refine ⟨y / T 1, ?_⟩
      rw [hT, div_mul_cancel₀ _ h]
  exact ⟨ContinuousLinearEquiv.ofBijective T (LinearMap.ker_eq_bot.mpr hb.1)
    (LinearMap.range_eq_top.mpr hb.2), rfl⟩

theorem vertical_fderiv_isInvertible {F : ℝ × ℝ → ℝ} {a b : ℝ}
    (hF : ContDiffAt ℝ 1 F (a, b)) (hpartial : deriv (fun y => F (a, y)) b ≠ 0) :
    (fderiv ℝ F (a, b) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
  have hcurve : HasDerivAt (fun y : ℝ => (a, y)) (0, 1) b :=
    (hasDerivAt_const b a).prodMk (hasDerivAt_id b)
  have hd := (hF.differentiableAt_one.hasFDerivAt.comp_hasDerivAt b hcurve).deriv
  apply isInvertible_real_of_apply_one_ne_zero
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← hd,
    Function.comp_def] using hpartial

end ANNS.ImplicitFunction

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.5. `MapsTo` expresses that the implicit function maps `I` to `J`.
The local C1 conclusion in particular gives the continuous function requested in ANNS. -/
theorem mini_exercise_4_5 {U : Set (ℝ × ℝ)} (hU : IsOpen U) {F : ℝ × ℝ → ℝ}
    (hF : ContDiffOn ℝ 1 F U) {a b : ℝ} (hab : (a, b) ∈ U) (hzero : F (a, b) = 0)
    (hpartial : deriv (fun y => F (a, y)) b ≠ 0) :
    ∃ (I J : Set ℝ) (f : ℝ → ℝ),
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧ I ×ˢ J ⊆ U ∧
      ContDiffOn ℝ 1 f I ∧ MapsTo f I J ∧ f a = b ∧
      ∀ x ∈ I, ∀ y ∈ J, F (x, y) = 0 ↔ y = f x := by
  have hFa := hF.contDiffAt (hU.mem_nhds hab)
  have hInv := ImplicitFunction.vertical_fderiv_isInvertible hFa hpartial
  let f : ℝ → ℝ := hFa.implicitFunction one_ne_zero hInv
  have hfbase : f a = b := hFa.implicitFunction_apply_self one_ne_zero hInv
  have hfc : ContDiffAt ℝ 1 f a := hFa.contDiffAt_implicitFunction one_ne_zero hInv
  have hEq : ∀ᶠ p in 𝓝 (a, b), F p = 0 ↔ f p.1 = p.2 := by
    simpa only [hzero] using hFa.eventually_apply_eq_iff_implicitFunction one_ne_zero hInv
  have hrectMem : U ∩ {p | F p = 0 ↔ f p.1 = p.2} ∈ 𝓝 (a, b) :=
    inter_mem (hU.mem_nhds hab) hEq
  obtain ⟨I₀, J, hI₀, haI₀, hJ, hbJ, hrect⟩ := mem_nhds_prod_iff'.mp hrectMem
  obtain ⟨K, hK, hfK⟩ := hfc.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨L, hLK, hL, haL⟩ := mem_nhds_iff.mp hK
  have hpre : f ⁻¹' J ∈ 𝓝 a := hfc.continuousAt.preimage_mem_nhds (by rw [hfbase]; exact hJ.mem_nhds hbJ)
  obtain ⟨P, hPsub, hP, haP⟩ := mem_nhds_iff.mp hpre
  refine ⟨I₀ ∩ L ∩ P, J, f, (hI₀.inter hL).inter hP, ⟨⟨haI₀, haL⟩, haP⟩,
    hJ, hbJ, ?_, hfK.mono (fun _ hx => hLK hx.1.2), ?_, hfbase, ?_⟩
  · intro p hp
    exact (hrect ⟨hp.1.1.1, hp.2⟩).1
  · intro x hx
    exact hPsub hx.2
  · intro x hx y hy
    exact (hrect ⟨hx.1.1, hy⟩).2.trans eq_comm

end ANNS.ChapterI
