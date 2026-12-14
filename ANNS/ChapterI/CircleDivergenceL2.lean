module

public import ANNS.ChapterI.CircleDivergenceRange

/-! # Actual L² solvability of the variable-coefficient divergence equation

The maximal L² kernel of -D(a D) is exactly the constant projection, and for
real uniformly positive a its actual L² range is precisely the zero-mean
subspace. Weak regularity and actual adjoint domains are proved dependencies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem partial_kernel_iff_graph (T : Operator.Map CircleL2 CircleL2) (u : CircleL2) :
    u ∈ T.ker ↔ (u,0) ∈ T.graph := by
  rw [LinearPMap.mem_ker_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨w,hw,hz⟩; exact ⟨w,hw.symm,hz⟩
  · rintro ⟨w,hw,hz⟩; exact ⟨w,hw.symm,hz⟩

theorem circleScalar_kernel_smooth (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) (u : CircleL2)
    (hu : u ∈ (circleScalarOperator (m+1) a).ker) :
    ∃ f : smoothCircle,smoothL2 f=u ∧ smoothOperator (m+1) a f=0 := by
  rw [partial_kernel_iff_graph,← weakScalar_iff_graph (m+1) a ha] at hu
  have he : (0 : CircleL2)=smoothL2 0 := (map_zero smoothL2).symm
  rw [he] at hu
  exact weakScalar_regular m a ha u 0 hu

theorem circleDivergence_kernel (a : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) :
    (circleScalarOperator 2 (divergenceCoefficients a)).ker=(circleDerivative 1).ker := by
  ext u
  constructor
  · intro hu
    obtain ⟨f,rfl,hf⟩ := circleScalar_kernel_smooth 1 (divergenceCoefficients a)
      (secondOrder_leading_ne a _ _ hd ha) u hu
    have hdf := (smoothDivergence_kernel_iff a f hd ha).mp hf
    rw [partial_kernel_iff_graph]
    have h := circleDerivative_smooth_graph 1 f
    change (smoothL2 f,smoothL2 (smoothDerivative 1 f)) ∈ _ at h
    rwa [hdf,map_zero] at h
  · intro hu
    rw [partial_kernel_iff_graph,circleDerivative_graph] at hu
    have hz : (0 : CircleL2)=ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (0 : smoothCircle).val := by
      exact (map_zero _).symm
    rw [hz] at hu
    obtain ⟨f,hf,hdf⟩ := weakCircleDerivative_regular 1 u 0 hu
    have hf' : smoothL2 f=u := (smoothL2_eq_toLp f).trans hf
    have hAf := (smoothDivergence_kernel_iff a f hd ha).mpr hdf
    rw [partial_kernel_iff_graph,← hf']
    have h := circleScalarOperator_smooth_graph 2 (divergenceCoefficients a) f
    rwa [hAf,map_zero] at h

theorem circleDivergence_kernel_iff (a : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) (u : CircleL2) :
    u ∈ (circleScalarOperator 2 (divergenceCoefficients a)).ker ↔ circleConstantProjection u=u := by
  rw [circleDivergence_kernel a hd ha,circleDerivative_kernel_iff (by decide : 0 < 1)]

theorem circleDivergence_range (a : smoothCircle) (hr : smoothConjugate a=a)
    {d : ℝ} (hd : 0 < d) (ha : ∀ x,d ≤ (a.val x).re) :
    (circleScalarOperator 2 (divergenceCoefficients a)).toFun.range=circleAverage.ker := by
  have hk : (circleDerivative 1).ker=(circleDerivative 2).ker := by
    ext u
    rw [circleDerivative_kernel_iff (by decide : 0 < 1),circleDerivative_kernel_iff (by decide : 0 < 2)]
  have hs : (circleDerivative 2).adjoint=circleDerivative 2 := circleDerivative_even_selfAdjoint 1
  have he := Operator.ker_adjoint (circleDerivative 2) (circleDerivative_dense 2)
  rw [hs] at he
  have ha' : ∀ x,(divergenceCoefficients a (Fin.last 2)).val x ≠ 0 :=
    secondOrder_leading_ne a (-smoothDerivative 1 a) 0 hd ha
  rw [circleScalarOperator_range_eq_adjoint_orthogonal 1 (divergenceCoefficients a) ha',
    divergence_selfAdjoint a hr hd ha,circleDivergence_kernel a hd ha,hk,he,
    Submodule.orthogonal_orthogonal_eq_closure]
  rw [show (circleDerivative 2).toFun.range.topologicalClosure=(circleDerivative 2).toFun.range from
    SetLike.coe_injective (circleDerivative_range_closed (by decide : 0 < 2)).closure_eq]
  exact circleDerivative_range (by decide : 0 < 2)

end ANNS.CircleSobolev
