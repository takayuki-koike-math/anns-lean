module

public import ANNS.ChapterI.CircleDivergenceSelfAdjoint
public import ANNS.ChapterI.CircleZeroCohomology
public import ANNS.ChapterI.CircleDerivativeDecomposition

/-! # The variable-coefficient circle divergence equation

For real positive smooth a, the kernel of -D(a D) consists of constants and
the smooth equation is solvable exactly for zero-mean data. Solutions become
unique on the zero-mean subspace. These are genuine differential operators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped Classical ComplexConjugate

namespace ANNS.CircleSobolev
open CircleForms
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem smoothDivergence_average (a f : smoothCircle) :
    averageLM (smoothOperator 2 (divergenceCoefficients a) f)=0 := by
  rw [smoothDivergence_action,map_neg]
  have h : smoothDerivative 1 (smoothMultiplyLM a (smoothDerivative 1 f)) ∈
      (smoothDerivativeLM 1).range := ⟨_,rfl⟩
  rw [smoothDerivative_range_eq_average_kernel (by decide : 0 < 1)] at h
  change averageLM (smoothDerivative 1 (smoothMultiplyLM a (smoothDerivative 1 f)))=0 at h
  rw [h,neg_zero]

theorem smoothConstantFunction_average (c : ℂ) : averageLM (constantFunction c)=c := by
  have he : constantFunction c=c • smoothFourierMonomial 0 := by
    apply smoothCircle_ext_lift
    intro t
    change c=c*fourier 0 (t : AddCircle (2*Real.pi))
    rw [fourier_zero,mul_one]
  rw [he,smoothConstant_average]

theorem smoothDerivative_zero_mean_unique (f : smoothCircle)
    (hd : smoothDerivative 1 f=0) (hm : averageLM f=0) : f=0 := by
  have hf := (derivative_zero_iff_constant f).mp hd
  have hz : f.val 0=0 := by rw [hf,smoothConstantFunction_average] at hm; exact hm
  rw [hf,hz]
  apply smoothCircle_ext_lift
  intro t
  rfl

theorem smoothDivergence_kernel_constants (a f : smoothCircle) {d : ℝ}
    (hd : 0 < d) (ha : ∀ x,d ≤ (a.val x).re) :
    smoothOperator 2 (divergenceCoefficients a) f=0 ↔ f=constantFunction (f.val 0) := by
  rw [smoothDivergence_kernel_iff a f hd ha,derivative_zero_iff_constant]

theorem smoothDivergence_range_iff (a : smoothCircle) (hr : smoothConjugate a=a)
    {d : ℝ} (hd : 0 < d) (ha : ∀ x,d ≤ (a.val x).re) (f : smoothCircle) :
    f ∈ (smoothOperator 2 (divergenceCoefficients a)).range ↔ averageLM f=0 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact smoothDivergence_average a g
  · intro hf
    obtain ⟨k,g,hk,hfg,_⟩ := circleScalar_smooth_selfAdjoint_decomposition 1
      (divergenceCoefficients a) (secondOrder_leading_ne a _ _ hd ha) (smoothDivergence_formal a hr) f
    have hmean := congrArg averageLM hfg
    rw [map_add,smoothDivergence_average,add_zero,hf] at hmean
    have hk0 := smoothDerivative_zero_mean_unique k ((smoothDivergence_kernel_iff a k hd ha).mp hk) hmean
    rw [hk0,zero_add] at hfg
    exact ⟨g,hfg⟩

theorem smoothDivergence_zero_mean_unique (a : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) {f g : smoothCircle}
    (he : smoothOperator 2 (divergenceCoefficients a) f=smoothOperator 2 (divergenceCoefficients a) g)
    (hf : averageLM f=0) (hg : averageLM g=0) : f=g := by
  apply sub_eq_zero.mp
  apply smoothDerivative_zero_mean_unique
  · apply (smoothDivergence_kernel_iff a (f-g) hd ha).mp
    rw [map_sub,he,sub_self]
  · rw [map_sub,hf,hg,sub_self]

theorem existsUnique_smoothDivergence (a : smoothCircle) (hr : smoothConjugate a=a)
    {d : ℝ} (hd : 0 < d) (ha : ∀ x,d ≤ (a.val x).re)
    (f : smoothCircle) (hf : averageLM f=0) :
    ∃! g : smoothCircle,averageLM g=0 ∧ smoothOperator 2 (divergenceCoefficients a) g=f := by
  obtain ⟨g,hg⟩ := (smoothDivergence_range_iff a hr hd ha f).mpr hf
  let w := g-constantFunction (averageLM g)
  have hm : averageLM w=0 := by
    dsimp [w]
    rw [map_sub,smoothConstantFunction_average,sub_self]
  have hc : smoothOperator 2 (divergenceCoefficients a) (constantFunction (averageLM g))=0 :=
    (smoothDivergence_kernel_iff a _ hd ha).mpr (derivative_constant _)
  have hw : smoothOperator 2 (divergenceCoefficients a) w=f := by
    dsimp [w]
    rw [map_sub,hc,sub_zero,hg]
  refine ⟨w,⟨hm,hw⟩,?_⟩
  intro z hz
  exact smoothDivergence_zero_mean_unique a hd ha (hz.2.trans hw.symm) hz.1 hm

end ANNS.CircleSobolev
