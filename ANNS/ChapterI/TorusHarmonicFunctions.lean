module

public import ANNS.ChapterI.ComplexTorusNativeEnergy

/-! # A consequence of I.8.38: every smooth harmonic function on the flat torus is constant

The actual gradient energy first forces all real coordinate derivatives to
vanish in Haar L2. The continuous-to-L2 embedding is injective, so the
derivatives vanish pointwise. The mean value theorem on the covering
space then proves constancy of the original native smooth function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.TorusSmooth
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem toL2_injective (n : ℕ) : Function.Injective (toL2 n) := by
  intro f g h
  apply Subtype.ext
  exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) (TorusL2.haar n) h

end ANNS.TorusSmooth

namespace ANNS.TorusWirtinger
open TorusSmooth WeakWirtinger

theorem derivatives_zero_of_laplacian_zero {n : ℕ} (f : space (2*n))
    (hf : negativeLaplacian f=0) (j : Fin n) :
    derivative (realVector j) f=0 ∧ derivative (imagVector j) f=0 := by
  have h := energy_gradient_inner f
  rw [hf,map_zero,inner_zero_left] at h
  have hr := congrArg Complex.re h
  have hs : (∑ i : Fin n,(‖toL2 (2*n) (derivative (realVector i) f)‖^2+
      ‖toL2 (2*n) (derivative (imagVector i) f)‖^2))=0 := by
    simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using hr.symm
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ add_nonneg (sq_nonneg ‖toL2 (2*n) (derivative (realVector i) f)‖)
      (sq_nonneg ‖toL2 (2*n) (derivative (imagVector i) f)‖))).mp hs j (Finset.mem_univ j)
  constructor
  · apply toL2_injective (2*n)
    rw [map_zero]
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖toL2 (2*n) (derivative (imagVector j) f)‖]
  · apply toL2_injective (2*n)
    rw [map_zero]
    apply norm_eq_zero.mp
    nlinarith [sq_nonneg ‖toL2 (2*n) (derivative (realVector j) f)‖]

theorem harmonic_cover_fderiv_zero {n : ℕ} (f : space (2*n))
    (hf : negativeLaplacian f=0) (x : Space n) : fderiv ℝ (complexCover f) x=0 := by
  have he : (fderiv ℝ (complexCover f) x).toLinearMap=0 := by
    apply (WirtingerSobolev.realBasis n).toBasis.ext
    intro i
    rcases i with ⟨j,a⟩
    fin_cases a
    · change fderiv ℝ (complexCover f) x ((WirtingerSobolev.realBasis n) ⟨j,0⟩)=0
      rw [WirtingerSobolev.realBasis_zero]
      rw [← congrFun (complexCover_derivative (realDirection j) f) x]
      have hj := (derivatives_zero_of_laplacian_zero f hf j).1
      change derivative (ComplexTorus.coordinates n (realDirection j)) f=0 at hj
      rw [hj]
      rfl
    · change fderiv ℝ (complexCover f) x ((WirtingerSobolev.realBasis n) ⟨j,1⟩)=0
      rw [WirtingerSobolev.realBasis_one]
      rw [← congrFun (complexCover_derivative (imagDirection j) f) x]
      have hj := (derivatives_zero_of_laplacian_zero f hf j).2
      change derivative (ComplexTorus.coordinates n (imagDirection j)) f=0 at hj
      rw [hj]
      rfl
  exact DFunLike.ext _ _ (fun v ↦ LinearMap.congr_fun he v)

theorem harmonic_const {n : ℕ} (f : space (2*n)) (hf : negativeLaplacian f=0)
    (x y : TorusL2.Torus (2*n)) : f.val x=f.val y := by
  obtain ⟨a,rfl⟩ := ComplexTorus.quotient_surjective n x
  obtain ⟨b,rfl⟩ := ComplexTorus.quotient_surjective n y
  exact is_const_of_fderiv_eq_zero ((complexCover_smooth f).differentiable (by simp))
    (harmonic_cover_fderiv_zero f hf) a b

end ANNS.TorusWirtinger

namespace ANNS.ComplexTorusNative

theorem harmonic_const {n : ℕ} (f : SmoothFunction n) (hf : negativeLaplacian f=0)
    (x y : TorusL2.Torus (2*n)) : f x=f y := by
  obtain ⟨g,rfl⟩ := (smoothFunctionEquiv n).surjective f
  rw [negativeLaplacian_equiv] at hf
  have hz : smoothFunctionEquiv n (0 : TorusSmooth.space (2*n))=0 :=
    (smoothFunctionEquiv n).map_zero
  have hg : TorusWirtinger.negativeLaplacian g=0 :=
    (smoothFunctionEquiv n).injective (hf.trans hz.symm)
  exact TorusWirtinger.harmonic_const g hg x y

end ANNS.ComplexTorusNative
