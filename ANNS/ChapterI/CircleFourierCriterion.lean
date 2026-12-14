module

public import ANNS.ChapterI.CircleFourierSobolev

/-! # Exact weighted Fourier membership and norm formulas

The Fourier model consists precisely of the actual circle L² classes whose
Fourier coefficients satisfy the weighted square-summability condition in
I.8.25. The zero frequency is included. ANNS's unnormalized coefficient and
norm conventions are related by the explicit factor `sqrt (2*pi)`.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped lp Classical

namespace ANNS.CircleSobolev
open ANNS.CompactDiagonal

theorem coefficient_weight_sq (k : ℕ) (u : Space k) (n : ℤ) :
    weight k n*‖coefficient k u n‖^2=‖normalizedEquiv k u n‖^2 := by
  rw [← coefficient_normalize k u n,norm_mul,mul_pow,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,rootWeight_sq]

theorem coefficient_hasSum (k : ℕ) (u : Space k) :
    HasSum (fun n ↦ weight k n*‖coefficient k u n‖^2) (‖u‖^2) := by
  simp_rw [coefficient_weight_sq]
  have h := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (normalizedEquiv k u)
  norm_num at h
  simpa only [(normalizedEquiv k).norm_map] using h

theorem coefficient_weighted_summable (k : ℕ) (u : Space k) :
    Summable (fun n ↦ weight k n*‖coefficient k u n‖^2) := (coefficient_hasSum k u).summable

theorem norm_sq_eq_weighted_coefficients (k : ℕ) (u : Space k) :
    ‖u‖^2=∑' n : ℤ,weight k n*‖coefficient k u n‖^2 := (coefficient_hasSum k u).tsum_eq.symm

theorem weighted_memℓp_iff (k : ℕ) (a : ℤ → ℂ) :
    Memℓp (fun n ↦ (rootWeight k n : ℂ)*a n) 2 ↔
      Summable (fun n ↦ weight k n*‖a n‖^2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [Real.rpow_two,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,rootWeight_sq]

def ofCoefficient (k : ℕ) (a : ℤ → ℂ) (ha : Summable (fun n ↦ weight k n*‖a n‖^2)) : Space k :=
  (normalizedEquiv k).symm ⟨fun n ↦ (rootWeight k n : ℂ)*a n,(weighted_memℓp_iff k a).mpr ha⟩

theorem coefficient_ofCoefficient (k : ℕ) (a : ℤ → ℂ)
    (ha : Summable (fun n ↦ weight k n*‖a n‖^2)) : coefficient k (ofCoefficient k a ha)=a := by
  funext n
  simp only [coefficient,ofCoefficient,LinearIsometryEquiv.apply_symm_apply]
  change (rootWeight k n : ℂ)*a n/(rootWeight k n : ℂ)=a n
  field_simp [rootWeight_complex_ne k n]

local instance criterion_period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

theorem mem_range_toCircleL2_iff (k : ℕ) (f : CircleL2) :
    f ∈ range (toCircleL2 k) ↔
      Summable (fun n ↦ weight k n*‖fourierCoeff f n‖^2) := by
  constructor
  · rintro ⟨u,rfl⟩
    simp_rw [toCircleL2_coefficient]
    exact coefficient_weighted_summable k u
  · intro hf
    refine ⟨ofCoefficient k (fourierCoeff f) hf,?_⟩
    apply (fourierBasis (T := 2*Real.pi)).repr.injective
    apply lp.ext
    funext n
    simp only [fourierBasis_repr,toCircleL2_coefficient,coefficient_ofCoefficient]

def annsCoefficient (k : ℕ) (u : Space k) (n : ℤ) : ℂ :=
  (Real.sqrt (2*Real.pi) : ℂ)*coefficient k u n

def annsNorm (k : ℕ) (u : Space k) : ℝ := Real.sqrt (2*Real.pi)*‖u‖

theorem anns_coefficient_hasSum (k : ℕ) (u : Space k) :
    HasSum (fun n ↦ weight k n*‖annsCoefficient k u n‖^2) ((annsNorm k u)^2) := by
  have h := (coefficient_hasSum k u).mul_left (2*Real.pi)
  convert h using 1
  · funext n
    simp only [annsCoefficient,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)]
    ring
  · simp only [annsNorm,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)]

end ANNS.CircleSobolev
