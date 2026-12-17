module

public import ANNS.ChapterIII.WeakDbarTest
public import ANNS.ChapterIII.HartogsSeparate
public import Mathlib.Analysis.Complex.Conformal

/-! # ANNS III.1.18. Cauchy–Riemann equations along the coordinate lines -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 525000

namespace ANNS.ChapterIII.CauchyRiemann

open Filter Set Metric
open scoped Topology NNReal Classical

open MeasureTheory LineDeriv WeakWirtinger LocalWeakWirtinger
open scoped ContDiff SchwartzMap

variable {n : ℕ} {D : Set (Space n)} {f g : Space n → ℂ}

abbrev coords (n : ℕ) := EuclideanSpace.equiv (Fin n) ℂ

theorem smul_realDirection (z : ℂ) (j : Fin n) :
    z • realDirection j = EuclideanSpace.single j z := by
  ext k
  by_cases hk : k = j <;> simp [realDirection,hk]

theorem coords_shift (x : Space n) (z : ℂ) (j : Fin n) :
    coords n (x + z • realDirection j) = coords n x + Pi.single j z := by
  rw [map_add,smul_realDirection]
  rfl

theorem coordinate_iff {x : Space n} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    DifferentiableAt ℂ (fun z : ℂ ↦ f (x + z • realDirection j)) 0 ↔
    LocalConvolution.dbar j f x = 0 := by
  let L := (ContinuousLinearMap.toSpanSingleton ℂ (realDirection j)).restrictScalars ℝ
  have he : x + L 0 = x := by simp
  have hd := (show HasFDerivAt f (fderiv ℝ f x) (x + L 0) by
    rw [he]; exact hf.hasFDerivAt).comp (0:ℂ) (L.hasFDerivAt.const_add x)
  change DifferentiableAt ℂ (f ∘ fun z ↦ x + L z) 0 ↔ _
  rw [differentiableAt_complex_iff_differentiableAt_real,and_iff_right hd.differentiableAt,
    hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]
  have hI : L Complex.I = imagDirection j := smul_realDirection _ _
  have h1 : L 1 = realDirection j := one_smul ℂ _
  rw [hI,h1,smul_eq_mul,LocalConvolution.dbar,mul_eq_zero,
    or_iff_right (by norm_num : (1/2:ℂ) ≠ 0)]
  generalize fderiv ℝ f x (realDirection j) = a
  generalize fderiv ℝ f x (imagDirection j) = b
  constructor
  · rintro rfl
    rw [← mul_assoc,Complex.I_mul_I]
    ring
  · intro h
    have hh := congrArg (fun t ↦ Complex.I * t) h
    simp only [mul_add,← mul_assoc,Complex.I_mul_I,neg_one_mul,mul_zero] at hh
    linear_combination -hh

theorem separate_coords_iff (hf : ContDiffOn ℝ ∞ f D) (hD : IsOpen D) :
    Hartogs.Separate ((coords n).symm ⁻¹' D) (f ∘ (coords n).symm) ↔ SmoothSolution D f := by
  have hd : ∀ x ∈ D, DifferentiableAt ℝ f x :=
    fun x hx ↦ (hf.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
  constructor
  · intro hs
    refine ⟨hf,fun j x hx ↦ (coordinate_iff (hd x hx) j).mp ?_⟩
    have hu := hs (coords n x) (by simpa only [mem_preimage,ContinuousLinearEquiv.symm_apply_apply]) j
    simpa only [Function.comp_apply,← coords_shift,ContinuousLinearEquiv.symm_apply_apply] using hu
  · intro hs y hy j
    have h := (coordinate_iff (hd _ hy) j).mpr (hs.2 j hy)
    have he (z : ℂ) :
        (coords n).symm (y + Pi.single j z) = (coords n).symm y + z • realDirection j := by
      apply (coords n).injective
      rw [coords_shift,ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
    simpa only [Function.comp_apply,he] using h

end ANNS.ChapterIII.CauchyRiemann
