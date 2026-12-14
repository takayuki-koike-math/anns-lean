module

public import ANNS.ChapterI.CompactDiagonalL2
public import ANNS.ChapterI.CircleSobolevWeights
public import Mathlib.Analysis.Fourier.AddCircle

/-! # The Fourier Hilbert scale on the circle, ANNS I.8.25

This is an actual Fourier-coefficient model, with the exact ANNS weight
`sum_{m=0}^k |n|^(2m)`. It embeds injectively and densely into the actual
circle L² space. The measure here is mathlib's probability Haar measure;
the unnormalized ANNS squared norm differs by the factor `2*pi`.
Comparison with the atlas-defined Sobolev completion is a separate task.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp Classical

namespace ANNS.CircleSobolev
open ANNS.CompactDiagonal

def Space (_k : ℕ) : Type := L2 ℤ

instance (k : ℕ) : NormedAddCommGroup (Space k) := inferInstanceAs (NormedAddCommGroup (L2 ℤ))
instance (k : ℕ) : NormedSpace ℂ (Space k) := inferInstanceAs (NormedSpace ℂ (L2 ℤ))
instance (k : ℕ) : InnerProductSpace ℂ (Space k) := inferInstanceAs (InnerProductSpace ℂ (L2 ℤ))
instance (k : ℕ) : CompleteSpace (Space k) := inferInstanceAs (CompleteSpace (L2 ℤ))

def normalizedEquiv (k : ℕ) : Space k ≃ₗᵢ[ℂ] L2 ℤ := LinearIsometryEquiv.refl ℂ _

def coefficient (k : ℕ) (u : Space k) (n : ℤ) : ℂ :=
  normalizedEquiv k u n/(rootWeight k n : ℂ)

theorem rootWeight_complex_ne (k : ℕ) (n : ℤ) : (rootWeight k n : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (rootWeight_pos k n).ne'

theorem coefficient_normalize (k : ℕ) (u : Space k) (n : ℤ) :
    (rootWeight k n : ℂ)*coefficient k u n=normalizedEquiv k u n := by
  unfold coefficient
  field_simp [rootWeight_complex_ne k n]

theorem coefficient_injective (k : ℕ) : Injective (coefficient k) := by
  intro u v h
  apply (normalizedEquiv k).injective
  apply lp.ext
  funext n
  rw [← coefficient_normalize k u n,← coefficient_normalize k v n,congrFun h n]

def ratio (k l : ℕ) (n : ℤ) : ℂ := (rootWeight k n/rootWeight l n : ℝ)

theorem ratio_norm_le {k l : ℕ} (hkl : k ≤ l) (n : ℤ) : ‖ratio k l n‖ ≤ 1 := by
  simpa only [ratio,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rootWeight_ratio_nonneg k l n)]
    using rootWeight_ratio_le_one hkl n

theorem ratio_ne (k l : ℕ) (n : ℤ) : ratio k l n ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero (rootWeight_pos k n).ne' (rootWeight_pos l n).ne')

def lower {k l : ℕ} (hkl : k ≤ l) : Space l →L[ℂ] Space k :=
  (normalizedEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((diagonal (ratio k l) zero_le_one (ratio_norm_le hkl)).comp
      (normalizedEquiv l).toContinuousLinearEquiv.toContinuousLinearMap)

theorem lower_normalized {k l : ℕ} (hkl : k ≤ l) (u : Space l) (n : ℤ) :
    normalizedEquiv k (lower hkl u) n=ratio k l n*normalizedEquiv l u n := rfl

theorem lower_coefficient {k l : ℕ} (hkl : k ≤ l) (u : Space l) :
    coefficient k (lower hkl u)=coefficient l u := by
  funext n
  simp only [coefficient,lower_normalized,ratio,Complex.ofReal_div]
  field_simp [rootWeight_complex_ne k n,rootWeight_complex_ne l n]

theorem lower_injective {k l : ℕ} (hkl : k ≤ l) : Injective (lower hkl) := by
  intro u v h
  apply coefficient_injective l
  rw [← lower_coefficient hkl u,← lower_coefficient hkl v,h]

theorem lower_dense {k l : ℕ} (hkl : k ≤ l) : DenseRange (lower hkl) :=
  (normalizedEquiv k).symm.surjective.denseRange.comp
    ((diagonal_dense (ratio k l) zero_le_one (ratio_norm_le hkl) (ratio_ne k l)).comp
      (normalizedEquiv l).surjective.denseRange
      (diagonal (ratio k l) zero_le_one (ratio_norm_le hkl)).continuous)
    (normalizedEquiv k).symm.continuous

theorem lower_norm_le {k l : ℕ} (hkl : k ≤ l) (u : Space l) : ‖lower hkl u‖ ≤ ‖u‖ := by
  change ‖(normalizedEquiv k).symm (diagonal (ratio k l) zero_le_one (ratio_norm_le hkl)
    (normalizedEquiv l u))‖ ≤ ‖u‖
  rw [(normalizedEquiv k).symm.norm_map]
  simpa only [one_mul,(normalizedEquiv l).norm_map] using
    (diagonal (ratio k l) zero_le_one (ratio_norm_le hkl)).le_of_opNorm_le
      (diagonal_norm_le _ _ _) (normalizedEquiv l u)

theorem lower_compact {k l : ℕ} (hkl : k < l) : IsCompactOperator (lower hkl.le) := by
  have hd : IsCompactOperator (diagonal (ratio k l) zero_le_one (ratio_norm_le hkl.le)) := by
    apply diagonal_compact
    intro ε hε
    obtain ⟨s,hs⟩ := rootWeight_ratio_decay hkl hε
    refine ⟨s,fun n hn ↦ ?_⟩
    simpa only [ratio,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rootWeight_ratio_nonneg k l n)]
      using hs n hn
  exact (hd.comp_clm (normalizedEquiv l).toContinuousLinearEquiv.toContinuousLinearMap).clm_comp
    (normalizedEquiv k).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem lower_self (k : ℕ) (u : Space k) : lower (le_refl k) u=u :=
  coefficient_injective k (lower_coefficient _ u)

theorem lower_trans {k l m : ℕ} (hkl : k ≤ l) (hlm : l ≤ m) (u : Space m) :
    lower hkl (lower hlm u)=lower (hkl.trans hlm) u := by
  apply coefficient_injective k
  rw [lower_coefficient,lower_coefficient,lower_coefficient]

local instance period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

abbrev CircleL2 := Lp ℂ 2 (AddCircle.haarAddCircle (T := 2*Real.pi))

def zeroFourierEquiv : Space 0 ≃ₗᵢ[ℂ] CircleL2 :=
  (normalizedEquiv 0).trans (fourierBasis (T := 2*Real.pi)).repr.symm

def toCircleL2 (k : ℕ) : Space k →L[ℂ] CircleL2 :=
  zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp (lower (Nat.zero_le k))

theorem toCircleL2_coefficient (k : ℕ) (u : Space k) (n : ℤ) :
    fourierCoeff (toCircleL2 k u) n=coefficient k u n := by
  rw [← fourierBasis_repr]
  change (fourierBasis (T := 2*Real.pi)).repr
    ((fourierBasis (T := 2*Real.pi)).repr.symm
      (normalizedEquiv 0 (lower (Nat.zero_le k) u))) n=_
  rw [LinearIsometryEquiv.apply_symm_apply]
  have h := congrFun (lower_coefficient (Nat.zero_le k) u) n
  simpa only [coefficient,rootWeight,weight,Real.sqrt_one,Complex.ofReal_one,div_one] using h

theorem toCircleL2_injective (k : ℕ) : Injective (toCircleL2 k) :=
  zeroFourierEquiv.injective.comp (lower_injective (Nat.zero_le k))

theorem toCircleL2_dense (k : ℕ) : DenseRange (toCircleL2 k) :=
  zeroFourierEquiv.surjective.denseRange.comp (lower_dense (Nat.zero_le k)) zeroFourierEquiv.continuous

theorem toCircleL2_lower {k l : ℕ} (hkl : k ≤ l) (u : Space l) :
    toCircleL2 k (lower hkl u)=toCircleL2 l u := by
  change zeroFourierEquiv (lower (Nat.zero_le k) (lower hkl u))=_
  rw [lower_trans]
  rfl

theorem toCircleL2_compact {k : ℕ} (hk : 0 < k) : IsCompactOperator (toCircleL2 k) :=
  (lower_compact hk).clm_comp zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap

end ANNS.CircleSobolev
