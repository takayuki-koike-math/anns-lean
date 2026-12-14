module

public import ANNS.ChapterI.ChartExteriorStokes

/-! # Integrating the actual exterior derivative over an oriented atlas

The top coefficient is evaluated on the standard frame. Compatibility follows
from the proved chart derivative rule and the determinant of a top form.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Set Function Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.OrientedAtlasIntegral

variable {E M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (c : A → OpenPartialHomeomorph M E)
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (C : OrientedCover c)

omit [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
theorem integral_zero (K : Compacts M) : integral c μ C K 0=0 := by
  simp [integral,finiteIntegral,chartIntegral]

omit [Measure.IsAddHaarMeasure μ] in
theorem integral_sum {J : Type*} (s : Finset J) (K : Compacts M) (f : J → A → E → ℂ)
    (hf : ∀ j ∈ s,∀ i,LocallyIntegrableOn (f j i) (c i).target μ) :
    integral c μ C K (∑ j ∈ s,f j)=∑ j ∈ s,integral c μ C K (f j) := by
  classical
  let P := compactPartition c C K
  change (∑ i,∫ y in (c (P.chart i)).target,
    P.weight i ((c (P.chart i)).symm y) • (∑ j ∈ s,f j) (P.chart i) y ∂μ)=_
  simp only [Finset.sum_apply,Finset.smul_sum]
  calc
    _=∑ i : P.Index,∑ j ∈ s,∫ y in (c (P.chart i)).target,
        P.weight i ((c (P.chart i)).symm y) • f j (P.chart i) y ∂μ := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_finsetSum _ (fun j hj ↦ chart_weight_integrable μ _ _ (hf j hj _)
        _ (P.weight i).property.continuous (P.compact i) (P.subordinate i))
    _=_ := Finset.sum_comm

end ANNS.OrientedAtlasIntegral

namespace ANNS.ManifoldExteriorDerivative
open BoxFormStokes OrientedAtlasIntegral

variable {n : ℕ} {M A : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]
    (c : A → OpenPartialHomeomorph M (Model n))

def derivativeCoefficients (η : Section (E := Model n) (M := M) n) (i : A) (y : Model n) : ℂ :=
  extDeriv (coordinate (c i) η) y (frame n)

theorem derivativeCoefficients_locallyIntegrable (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target) (i : A) :
    LocallyIntegrableOn (derivativeCoefficients c η i) (c i).target :=
  ((ExteriorPairing.evaluate (frame n)).continuous.comp_continuousOn
    (ExteriorDerivative.contDiffOn_extDeriv _ ℂ n (c i).open_target (hη i)).continuousOn).locallyIntegrableOn
      (c i).open_target.measurableSet

theorem derivativeCoefficients_supported (η : Section (E := Model n) (M := M) n)
    {K : Set M} (hK : IsClosed K) (hηK : ∀ x ∉ K,η x=0) :
    Supported c K (derivativeCoefficients c η) := by
  intro i y hy hyK
  change extDeriv (coordinate (c i) η) y (frame n)=0
  rw [extDeriv_coordinate_zero (c i) η hK hηK hy hyK]
  rfl

theorem derivativeCoefficients_compatible (C : OrientedCover c)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target) :
    Compatible c (derivativeCoefficients c η) := by
  intro i j y hy
  unfold derivativeCoefficients
  rw [extDeriv_coordinate_transition _ _ (C.smooth i) (C.smooth j) η hy
    (((hη j).differentiableOn (by simp)).differentiableAt
      ((c j).open_target.mem_nhds ((c j).map_source hy.2)))]
  have hb : (Pi.basisFun ℝ (Fin (n+1)) : Fin (n+1) → Model n)=frame n := by
    ext k l
    simp [Pi.basisFun_apply,frame]
  have H := OrientedTopForm.pullback_coefficient (Pi.basisFun ℝ (Fin (n+1)))
    (extDeriv (coordinate (c j) η) ((c i).symm.trans (c j) y)).toAlternatingMap
      (fderiv ℝ ((c i).symm.trans (c j)) y).toLinearMap
  rw [hb] at H
  exact H

variable [IsManifold 𝓘(ℝ,Model n) ∞ M] [T2Space M] [SigmaCompactSpace M]
    (C : OrientedCover c)

theorem atlas_stokes_single_chart (K : Compacts M)
    (η : Section (E := Model n) (M := M) n)
    (hη : ∀ i,ContDiffOn ℝ ∞ (coordinate (c i) η) (c i).target)
    (hηK : ∀ x ∉ K,η x=0) (j : A) (hKj : (K : Set M) ⊆ (c j).source) :
    integral c volume C K (derivativeCoefficients c η)=0 := by
  rw [integral_eq_chart c volume C K _ (derivativeCoefficients_locallyIntegrable c η hη)
    (derivativeCoefficients_supported c η K.isCompact.isClosed hηK)
    (derivativeCoefficients_compatible c C η hη) j hKj]
  exact chart_stokes (c j) η K hKj hηK (hη j)

end ANNS.ManifoldExteriorDerivative
