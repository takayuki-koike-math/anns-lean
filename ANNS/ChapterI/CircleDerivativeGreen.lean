module

public import ANNS.ChapterI.CircleDerivativeAdjoint
public import ANNS.ChapterI.CirclePeriodicPeriods

/-! # Circle closed ranges, decomposition and compact Green operators

For every positive derivative order the actual L² range is the mean-zero
subspace. The Green operator is compact and solves modulo the constant
projection. The smooth image is precisely the smooth part of the L² range.
These are circle cases of I.8.32–35, not general manifold assertions.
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

def circleAverage : CircleL2 →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 0).comp
    ((normalizedEquiv 0).toContinuousLinearEquiv.toContinuousLinearMap.comp
      zeroFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem circleAverage_coefficient (u : CircleL2) :
    circleAverage u=coefficient 0 (zeroFourierEquiv.symm u) 0 := by
  simp [circleAverage,coefficient,rootWeight,weight,lp.evalCLM,lp.evalₗ]

theorem circleDerivative_range {m : ℕ} (hm : 0 < m) :
    (circleDerivative m).toFun.range=circleAverage.ker := by
  ext v
  change (∃ u : (circleDerivative m).domain,circleDerivative m u=v) ↔ circleAverage v=0
  rw [circleAverage_coefficient]
  constructor
  · rintro ⟨u,rfl⟩
    have h := (circleDerivative_graph m _ _).mp ((circleDerivative m).mem_graph u)
    have hc := weakCircleDerivative_coefficient h 0
    simpa only [Int.cast_zero,zero_mul,zero_pow (Nat.ne_zero_of_lt hm)] using hc.symm
  · intro hv
    let w := inverseDerivative 0 m (zeroFourierEquiv.symm v)
    have hc : constantMode 0 (zeroFourierEquiv.symm v)=0 := by
      apply coefficient_injective 0
      funext n
      rw [constantMode_coefficient,hv]
      simp [coefficient]
    have hd : derivative 0 m w=zeroFourierEquiv.symm v := by
      have h := derivative_inverseDerivative 0 m (zeroFourierEquiv.symm v)
      simpa only [hc,add_zero] using h
    have hg : (toCircleL2 (0+m) w,v) ∈ (circleDerivative m).graph := by
      rw [circleDerivative_graph,weakCircleDerivative_iff_sobolev]
      exact ⟨w,rfl,by rw [hd,LinearIsometryEquiv.apply_symm_apply]⟩
    obtain ⟨u,_,hu⟩ := (circleDerivative m).mem_graph_iff.mp hg
    exact ⟨u,hu⟩

theorem circleDerivative_range_closed {m : ℕ} (hm : 0 < m) :
    IsClosed ((circleDerivative m).toFun.range : Set CircleL2) := by
  rw [circleDerivative_range hm]
  exact circleAverage.isClosed_ker

theorem circleDerivative_even_decomposition {m : ℕ} (hm : 0 < m) (u : CircleL2) :
    ∃ c ∈ (circleDerivative (2*m)).ker,∃ v ∈ (circleDerivative (2*m)).toFun.range,c+v=u :=
  Operator.selfAdjoint_decomposition (circleDerivative (2*m)) (circleDerivative_dense (2*m))
    (circleDerivative_even_closed m) (circleDerivative_even_selfAdjoint m)
    (circleDerivative_range_closed (Nat.mul_pos (by decide) hm)) u

def circleGreen (m : ℕ) : CircleL2 →L[ℂ] CircleL2 :=
  (toCircleL2 (0+m)).comp ((inverseDerivative 0 m).comp
    zeroFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

def circleConstantProjection : CircleL2 →L[ℂ] CircleL2 :=
  zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((constantMode 0).comp zeroFourierEquiv.symm.toContinuousLinearEquiv.toContinuousLinearMap)

theorem circleGreen_graph (m : ℕ) (u : CircleL2) :
    (circleGreen m u,u-circleConstantProjection u) ∈ (circleDerivative m).graph := by
  rw [circleDerivative_graph,weakCircleDerivative_iff_sobolev]
  refine ⟨inverseDerivative 0 m (zeroFourierEquiv.symm u),rfl,?_⟩
  have h := derivative_inverseDerivative 0 m (zeroFourierEquiv.symm u)
  have he : derivative 0 m (inverseDerivative 0 m (zeroFourierEquiv.symm u))=
      zeroFourierEquiv.symm u-constantMode 0 (zeroFourierEquiv.symm u) := eq_sub_of_add_eq h
  rw [he,map_sub,LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem circleGreen_compact {m : ℕ} (hm : 0 < m) : IsCompactOperator (circleGreen m) := by
  exact (toCircleL2_compact (k := 0+m) (by omega)).comp_clm _

theorem circleAverage_smooth (f : smoothCircle) :
    circleAverage (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val)=
      fourierCoeff f.val 0 := by
  rw [← zeroFourierEquiv_smooth,circleAverage_coefficient,
    LinearIsometryEquiv.symm_apply_apply,smoothFourierLM_coefficient]

theorem smoothDerivative_range_iff_circleRange (m : ℕ) (f : smoothCircle) :
    f ∈ (smoothDerivativeLM m).range ↔
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val ∈
        (circleDerivative m).toFun.range := by
  constructor
  · rintro ⟨g,rfl⟩
    have h := circleDerivative_smooth_graph m g
    rw [zeroFourierEquiv_smooth,zeroFourierEquiv_smooth] at h
    obtain ⟨u,_,hu⟩ := (circleDerivative m).mem_graph_iff.mp h
    exact ⟨u,hu⟩
  · rintro ⟨u,hu⟩
    change circleDerivative m u=ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val at hu
    have h := (circleDerivative_graph m _ _).mp ((circleDerivative m).mem_graph u)
    rw [hu] at h
    obtain ⟨g,_,hg⟩ := weakCircleDerivative_regular m u.val f h
    exact ⟨g,hg⟩

theorem smoothDerivative_range_eq_average_kernel {m : ℕ} (hm : 0 < m) :
    (smoothDerivativeLM m).range=averageLM.ker := by
  ext f
  rw [smoothDerivative_range_iff_circleRange,circleDerivative_range hm]
  change circleAverage _=0 ↔ averageLM f=0
  rw [circleAverage_smooth,averageLM_fourier]

end ANNS.CircleSobolev
