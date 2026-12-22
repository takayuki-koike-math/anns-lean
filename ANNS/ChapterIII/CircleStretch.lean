module

public import ANNS.ChapterIII.CircleGrid
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Denjoy's derivative inequality for C² lifts

The logarithmic derivative is Lipschitz, so its orbit sums have
uniformly bounded oscillation along good rational approximants.
A unit interval always returns to a unit interval. The mean value
theorem supplies a point of reference where the derivative is one.
-/

@[expose] public section

open Function Finset

namespace ANNS.ChapterIII.Dynamics.Denjoy

noncomputable section

theorem positive_derivative (F : CircleDeg1Liftˣ)
    (hf : Differentiable ℝ (F : CircleDeg1Lift))
    (hg : Differentiable ℝ (↑F⁻¹ : CircleDeg1Lift)) (x : ℝ) :
    0 < deriv (F : CircleDeg1Lift) x := by
  let f : CircleDeg1Lift := F
  let g : CircleDeg1Lift := ↑F⁻¹
  have hi : g ∘ f = id := by
    funext x
    change (↑F⁻¹ * ↑F : CircleDeg1Lift) x = x
    simp
  have h := (hg (f x)).hasDerivAt.comp x (hf x).hasDerivAt
  rw [show ((↑F⁻¹ : CircleDeg1Lift) : ℝ → ℝ) ∘ (F : CircleDeg1Lift) = id from hi] at h
  have hn := h.unique (hasDerivAt_id x)
  refine lt_of_le_of_ne f.monotone.deriv_nonneg (fun he => ?_)
  rw [← he, mul_zero] at hn
  exact zero_ne_one hn

theorem periodic_log_deriv (f : CircleDeg1Lift) : Periodic (fun x => Real.log (deriv f x)) 1 := by
  intro x
  change Real.log (deriv f (x+1)) = Real.log (deriv f x)
  rw [← deriv_comp_add_const, show (fun y => f (y+1)) = (fun y => f y + 1)
      from funext f.map_add_one, deriv_add_const]

theorem lipschitz_periodic {φ : ℝ → ℝ} (hp : Periodic φ 1) (hc : ContDiff ℝ 1 φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y, |φ x - φ y| ≤ L * |x-y| := by
  obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)) hc.continuous_deriv_one.abs.continuousOn
  refine ⟨|deriv φ z|,abs_nonneg _,?_⟩
  have hd (x : ℝ) : |deriv φ x| ≤ |deriv φ z| := by
    have hh : Periodic φ (⌊x⌋ : ℝ) := by simpa using hp.zsmul ⌊x⌋
    have hh' : deriv φ (Int.fract x) = deriv φ x := by
      have ha : deriv φ (Int.fract x + ⌊x⌋) = deriv φ (Int.fract x) := by
        rw [← deriv_comp_add_const, (show (fun y => φ (y + ⌊x⌋)) = φ from funext hh)]
      rw [Int.fract_add_floor] at ha
      exact ha.symm
    rw [← hh']
    exact hz ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hxy (x y : ℝ) (h : x < y) : |φ y - φ x| ≤ |deriv φ z| * |y - x| := by
    obtain ⟨c,_,hc'⟩ := exists_deriv_eq_slope φ h hc.continuous.continuousOn
      (hc.differentiable one_ne_zero).differentiableOn
    specialize hd c
    rw [hc', abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h.ne'))] at hd
    exact hd
  intro x y
  rcases lt_trichotomy x y with h | rfl | h
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact hxy x y h
  · simp
  · exact hxy y x h

theorem iterate_log (f : CircleDeg1Lift) (hf : Differentiable ℝ f) (hp : ∀ x, 0 < deriv f x)
    (n : ℕ) (x : ℝ) :
    HasDerivAt f^[n] (Real.exp (∑ i ∈ range n, Real.log (deriv f (f^[i] x)))) x := by
  induction n with
  | zero => simpa using hasDerivAt_id x
  | succ n ih =>
    rw [iterate_succ',sum_range_succ,add_comm,Real.exp_add,Real.exp_log (hp _)]
    exact (hf _).hasDerivAt.comp x ih

theorem reference_point (f : CircleDeg1Lift) (hf : Differentiable ℝ f)
    (hp : ∀ x, 0 < deriv f x) (n : ℕ) :
    ∃ x, (∑ i ∈ range n, Real.log (deriv f (f^[i] x))) = 0 := by
  have hi : f^[n] 1 = f^[n] 0 + 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, f.map_add_one]
  obtain ⟨c,_,hc⟩ := exists_hasDerivAt_eq_slope f^[n] (fun x =>
    Real.exp (∑ i ∈ range n, Real.log (deriv f (f^[i] x)))) zero_lt_one
    (hf.continuous.iterate n).continuousOn (fun x _ => iterate_log f hf hp n x)
  refine ⟨c, (Real.exp_eq_one_iff _).mp ?_⟩
  rw [hc,hi]
  ring

theorem bounded_stretch (F : CircleDeg1Liftˣ)
    (hf : ContDiff ℝ 2 (F : CircleDeg1Lift))
    (hg : Differentiable ℝ (↑F⁻¹ : CircleDeg1Lift))
    {H : CircleDeg1Lift} {α : ℝ} (hs : ∀ x, H ((F : CircleDeg1Lift) x) = H x + α) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℤ) (q : ℕ), IsCoprime p (q:ℤ) → 0 < q →
      |(q:ℝ)*α - p| < 1 / (q:ℝ) → ∀ x y : ℝ, x < y →
      D * (y-x) ≤ (F : CircleDeg1Lift)^[q] y - (F : CircleDeg1Lift)^[q] x := by
  let f : CircleDeg1Lift := F
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hp := positive_derivative F hd hg
  have hc : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  obtain ⟨L,hL,hl⟩ := lipschitz_periodic (periodic_log_deriv f) (hc.log (fun x => (hp x).ne'))
  refine ⟨Real.exp (-(8*L)),Real.exp_pos _,?_⟩
  intro p q hcop hq he x y hxy
  obtain ⟨z,hz⟩ := reference_point f hd hp q
  obtain ⟨c,_,hder⟩ := exists_hasDerivAt_eq_slope f^[q] (fun x =>
    Real.exp (∑ i ∈ range q, Real.log (deriv f (f^[i] x)))) hxy
    (hd.continuous.iterate q).continuousOn (fun x _ => iterate_log f hd hp q x)
  have hsum := distortion hs hcop hq he (periodic_log_deriv f) hL hl z c
  rw [hz] at hsum
  rw [← le_div_iff₀ (sub_pos.mpr hxy), ← hder, Real.exp_le_exp]
  linarith only [hsum]

end
end ANNS.ChapterIII.Dynamics.Denjoy
