module

public import ANNS.ChapterI.CircleDerivativeRegularity

/-! # Weak L² derivatives on the actual circle

Testing against genuine smooth circle functions gives the Fourier multiplier law.
The maximal weak domain is exactly the Sobolev domain, and a smooth right-hand
side has a smooth solution representative. No weak regularity input is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem zero_inner_coefficient (u v : Space 0) :
    inner ℂ u v=∑' n : ℤ,conj (coefficient 0 u n)*coefficient 0 v n := by
  change inner ℂ (normalizedEquiv 0 u) (normalizedEquiv 0 v)=_
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp [coefficient,rootWeight,weight,RCLike.inner_apply,mul_comm]

theorem conjugate_derivative_factor (m : ℕ) (n : ℤ) :
    (-1 : ℂ)^m*conj (((n : ℂ)*Complex.I)^m)=((n : ℂ)*Complex.I)^m := by
  rw [map_pow,← mul_pow]
  congr 1
  simp

theorem derivative_pairing (m : ℕ) (u v : Space (0+m)) :
    inner ℂ (lower (Nat.zero_le (0+m)) u) (derivative 0 m v)=
      (-1 : ℂ)^m*inner ℂ (derivative 0 m u) (lower (Nat.zero_le (0+m)) v) := by
  rw [zero_inner_coefficient,zero_inner_coefficient,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [lower_coefficient,derivative_coefficient,derivative_coefficient,lower_coefficient,map_mul]
  have h := conjugate_derivative_factor m n
  calc
    _ = (((n : ℂ)*Complex.I)^m)*(conj (coefficient (0+m) u n)*coefficient (0+m) v n) := by ring
    _ = ((-1 : ℂ)^m*conj (((n : ℂ)*Complex.I)^m))*
        (conj (coefficient (0+m) u n)*coefficient (0+m) v n) :=
      congrArg (fun z : ℂ ↦ z*(conj (coefficient (0+m) u n)*coefficient (0+m) v n)) h.symm
    _ = _ := by ring

theorem monomial_fourier_zero (n : ℤ) :
    normalizedEquiv 0 (smoothFourierLM 0 (smoothFourierMonomial n))=lp.single 2 n 1 := by
  apply lp.ext
  funext j
  have h := smoothFourierLM_coefficient 0 (smoothFourierMonomial n) j
  simpa [coefficient,rootWeight,weight,smoothFourierMonomial,fourierCoeff_fourier,
    lp.coeFn_single] using h

theorem monomial_derivative (m : ℕ) (n : ℤ) :
    smoothDerivative m (smoothFourierMonomial n)=
      (((n : ℂ)*Complex.I)^m) • smoothFourierMonomial n := by
  apply smoothFourierLM_injective 0
  apply coefficient_injective 0
  funext j
  rw [smoothFourierLM_coefficient,map_smul,coefficient_smul,smoothFourierLM_coefficient,
    smoothDerivative_fourier]
  change ((j : ℂ)*Complex.I)^m*fourierCoeff (fourier n : AddCircle (2*Real.pi) → ℂ) j=_
  rw [fourierCoeff_fourier]
  change _=(((n : ℂ)*Complex.I)^m)*fourierCoeff (fourier n : AddCircle (2*Real.pi) → ℂ) j
  rw [fourierCoeff_fourier]
  by_cases h : j=n
  · subst j; rfl
  · simp [Pi.single_eq_of_ne h]

theorem monomial_inner_zero (n : ℤ) (u : Space 0) :
    inner ℂ (smoothFourierLM 0 (smoothFourierMonomial n)) u=coefficient 0 u n := by
  rw [← (normalizedEquiv 0).inner_map_map,monomial_fourier_zero,lp.inner_single_left]
  simp [coefficient,rootWeight,weight,RCLike.inner_apply]

def HasWeakCircleDerivative (m : ℕ) (u v : CircleL2) : Prop :=
  ∀ f : smoothCircle,
    inner ℂ (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val) v=
      (-1 : ℂ)^m*inner ℂ
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ (smoothDerivative m f).val) u

theorem zeroFourierEquiv_smooth (f : smoothCircle) :
    zeroFourierEquiv (smoothFourierLM 0 f)=
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val := by
  have h := toCircleL2_smooth 0 f
  change zeroFourierEquiv (lower (Nat.zero_le 0) (smoothFourierLM 0 f))=_ at h
  rwa [lower_self] at h

theorem weakCircleDerivative_coefficient {m : ℕ} {u v : CircleL2}
    (h : HasWeakCircleDerivative m u v) (n : ℤ) :
    ((n : ℂ)*Complex.I)^m*coefficient 0 (zeroFourierEquiv.symm u) n=
      coefficient 0 (zeroFourierEquiv.symm v) n := by
  have H := h (smoothFourierMonomial n)
  rw [← zeroFourierEquiv_smooth,← zeroFourierEquiv_smooth] at H
  have he (f : smoothCircle) (w : CircleL2) :
      inner ℂ (zeroFourierEquiv (smoothFourierLM 0 f)) w=
        inner ℂ (smoothFourierLM 0 f) (zeroFourierEquiv.symm w) := by
    rw [← zeroFourierEquiv.inner_map_map]
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [he,he,monomial_derivative,map_smul,inner_smul_left,
    monomial_inner_zero,monomial_inner_zero,← mul_assoc,conjugate_derivative_factor] at H
  exact H.symm

theorem lower_smoothFourier {k l : ℕ} (hkl : k ≤ l) (f : smoothCircle) :
    lower hkl (smoothFourierLM l f)=smoothFourierLM k f := by
  apply coefficient_injective k
  funext n
  rw [lower_coefficient,smoothFourierLM_coefficient,smoothFourierLM_coefficient]

theorem sobolev_weakCircleDerivative (m : ℕ) (u : Space (0+m)) :
    HasWeakCircleDerivative m (toCircleL2 (0+m) u) (zeroFourierEquiv (derivative 0 m u)) := by
  intro f
  rw [← zeroFourierEquiv_smooth,← zeroFourierEquiv_smooth]
  change inner ℂ (zeroFourierEquiv (smoothFourierLM 0 f)) (zeroFourierEquiv (derivative 0 m u))=
    (-1 : ℂ)^m*inner ℂ (zeroFourierEquiv (smoothFourierLM 0 (smoothDerivative m f)))
      (zeroFourierEquiv (lower (Nat.zero_le (0+m)) u))
  rw [zeroFourierEquiv.inner_map_map,zeroFourierEquiv.inner_map_map]
  have h := derivative_pairing m (smoothFourierLM (0+m) f) u
  rwa [lower_smoothFourier,derivative_smooth] at h

theorem coefficient_derivative_lift (m : ℕ) (u v : Space 0)
    (h : ∀ n : ℤ,((n : ℂ)*Complex.I)^m*coefficient 0 u n=coefficient 0 v n) :
    ∃ w : Space (0+m),lower (Nat.zero_le (0+m)) w=u ∧ derivative 0 m w=v := by
  let w := inverseDerivative 0 m v+constantVector (0+m) (coefficient 0 u 0)
  have hc : coefficient (0+m) w=coefficient 0 u := by
    funext n
    simp only [w,coefficient_add,inverseDerivative_coefficient,constantVector_coefficient]
    by_cases hn : n=0
    · simp [hn]
    · simp only [ite_eq_right hn,add_zero]
      rw [← h n]
      exact mul_div_cancel_left₀ _ (pow_ne_zero m (mul_ne_zero (by exact_mod_cast hn) Complex.I_ne_zero))
  refine ⟨w,?_,?_⟩
  · apply coefficient_injective 0
    rw [lower_coefficient,hc]
  · apply coefficient_injective 0
    funext n
    rw [derivative_coefficient,hc,h n]

theorem weakCircleDerivative_iff_sobolev (m : ℕ) (u v : CircleL2) :
    HasWeakCircleDerivative m u v ↔ ∃ w : Space (0+m),
      toCircleL2 (0+m) w=u ∧ zeroFourierEquiv (derivative 0 m w)=v := by
  constructor
  · intro h
    obtain ⟨w,hw,hd⟩ := coefficient_derivative_lift m
      (zeroFourierEquiv.symm u) (zeroFourierEquiv.symm v) (weakCircleDerivative_coefficient h)
    refine ⟨w,?_,?_⟩
    · change zeroFourierEquiv (lower (Nat.zero_le (0+m)) w)=u
      rw [hw,LinearIsometryEquiv.apply_symm_apply]
    · rw [hd,LinearIsometryEquiv.apply_symm_apply]
  · rintro ⟨w,rfl,rfl⟩
    exact sobolev_weakCircleDerivative m w

theorem weakCircleDerivative_regular (m : ℕ) (u : CircleL2) (f : smoothCircle)
    (h : HasWeakCircleDerivative m u
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val)) :
    ∃ g : smoothCircle,
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ g.val=u ∧
        smoothDerivative m g=f := by
  obtain ⟨w,hw,hd⟩ := (weakCircleDerivative_iff_sobolev m u _).mp h
  rw [← zeroFourierEquiv_smooth] at hd
  obtain ⟨g,hg,hgf⟩ := derivative_regular 0 m w f (zeroFourierEquiv.injective hd)
  refine ⟨g,?_,hgf⟩
  rw [← toCircleL2_smooth (0+m) g,hg,hw]

theorem weakCircleDerivative_unique {m : ℕ} {u v w : CircleL2}
    (hv : HasWeakCircleDerivative m u v) (hw : HasWeakCircleDerivative m u w) : v=w := by
  apply zeroFourierEquiv.symm.injective
  apply coefficient_injective 0
  funext n
  exact (weakCircleDerivative_coefficient hv n).symm.trans (weakCircleDerivative_coefficient hw n)

end ANNS.CircleSobolev
