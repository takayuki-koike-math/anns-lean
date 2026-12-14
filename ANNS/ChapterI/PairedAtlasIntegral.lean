module

public import ANNS.ChapterI.AtlasFormPairing

/-! # Integrating the actual exterior pairing of vector-valued coordinate form families

Coordinate form families transform by the derivative of chart changes and the
actual inverse dual-frame action. Their paired top coefficients are therefore
compatible and locally L1. The previously constructed global integral applies
without assuming an integration functional. The adapter to the tangent/exterior
bundle and the global LF-current continuity are separate remaining work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.ExteriorPairing

variable {E F M A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [TopologicalSpace M] (c : A → OpenPartialHomeomorph M E)
    (T : A → A → E → F ≃L[ℂ] F)

def FrameCompatible (α : A → E → Form E F ι) : Prop :=
  ∀ i j y,y ∈ ((c i).symm.trans (c j)).source →
    α i y=((T i j y).toContinuousLinearMap.restrictScalars ℝ).compContinuousAlternatingMap
      ((α j ((c i).symm.trans (c j) y)).compContinuousLinearMap
        (fderiv ℝ ((c i).symm.trans (c j)) y))

def DualFrameCompatible (η : A → E → Form E (F →L[ℂ] ℂ) κ) : Prop :=
  ∀ i j y,y ∈ ((c i).symm.trans (c j)).source →
    η i y=((dualChange (T i j y)).restrictScalars ℝ).compContinuousAlternatingMap
      ((η j ((c i).symm.trans (c j) y)).compContinuousLinearMap
        (fderiv ℝ ((c i).symm.trans (c j)) y))

variable (b : Module.Basis (ι ⊕ κ) ℝ E)
    (α : A → E → Form E F ι) (η : A → E → Form E (F →L[ℂ] ℂ) κ)

def pairedCoefficients : A → E → ℂ := fun i y ↦ wedgeAlgebraic (α i y) (η i y) b

theorem pairedCoefficients_compatible (hα : FrameCompatible c T α) (hη : DualFrameCompatible c T η) :
    OrientedAtlasIntegral.Compatible c (pairedCoefficients b α η) := by
  intro i j y hy
  unfold pairedCoefficients
  rw [hα i j y hy,hη i j y hy]
  exact wedge_framed_pullback_coefficient b _ _ _ _

theorem pairedCoefficients_supported (K : Set M)
    (hηK : ∀ i y,y ∈ (c i).target → (c i).symm y ∉ K → η i y=0) :
    OrientedAtlasIntegral.Supported c K (pairedCoefficients b α η) := by
  intro i y hy hK
  unfold pairedCoefficients
  rw [hηK i y hy hK,← coefficient_eq_wedge]
  exact (coefficient b (α i y)).map_zero

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

theorem pairedCoefficients_locallyIntegrable
    (hα : ∀ i,LocallyIntegrableOn (α i) (c i).target μ)
    (hη : ∀ i,ContinuousOn (η i) (c i).target) (i : A) :
    LocallyIntegrableOn (pairedCoefficients b α η i) (c i).target μ :=
  locallyIntegrableOn_wedge b μ (c i).open_target _ _ (hα i) (hη i)

variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Measure.IsAddHaarMeasure μ] (C : OrientedAtlasIntegral.OrientedCover c)

/-- The actual globally defined integral of the paired coordinate form families. -/
def pairedAtlasIntegral (K : Compacts M) : ℂ :=
  OrientedAtlasIntegral.integral c μ C K (pairedCoefficients b α η)

theorem pairedAtlasIntegral_eq_partition (K : Compacts M)
    (hα : ∀ i,LocallyIntegrableOn (α i) (c i).target μ)
    (hη : ∀ i,ContinuousOn (η i) (c i).target)
    (hαt : FrameCompatible c T α) (hηt : DualFrameCompatible c T η)
    (hηK : ∀ i y,y ∈ (c i).target → (c i).symm y ∉ K → η i y=0)
    (P : CompactSmoothPartition (E := E) (fun i ↦ (c i).source) K) :
    pairedAtlasIntegral c b α η μ C K=
      ∑ i,∫ y in (c (P.chart i)).target,
        P.weight i ((c (P.chart i)).symm y) • wedgeAlgebraic (α (P.chart i) y) (η (P.chart i) y) b ∂μ :=
  OrientedAtlasIntegral.integral_eq_partition c μ C K _
    (pairedCoefficients_locallyIntegrable c b α η μ hα hη)
    (pairedCoefficients_supported c b α η K hηK)
    (pairedCoefficients_compatible c T b α η hαt hηt) P Subset.rfl

theorem pairedAtlasIntegral_support_independent (K L : Compacts M)
    (hα : ∀ i,LocallyIntegrableOn (α i) (c i).target μ)
    (hη : ∀ i,ContinuousOn (η i) (c i).target)
    (hαt : FrameCompatible c T α) (hηt : DualFrameCompatible c T η)
    (hηK : ∀ i y,y ∈ (c i).target → (c i).symm y ∉ K → η i y=0)
    (hηL : ∀ i y,y ∈ (c i).target → (c i).symm y ∉ L → η i y=0) :
    pairedAtlasIntegral c b α η μ C K=pairedAtlasIntegral c b α η μ C L :=
  OrientedAtlasIntegral.integral_support_independent c μ C K L _
    (pairedCoefficients_locallyIntegrable c b α η μ hα hη)
    (pairedCoefficients_supported c b α η K hηK)
    (pairedCoefficients_supported c b α η L hηL)
    (pairedCoefficients_compatible c T b α η hαt hηt)

omit [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
theorem pairedAtlasIntegral_ae_left (K : Compacts M) (α' : A → E → Form E F ι)
    (h : ∀ i,α i =ᵐ[μ.restrict (c i).target] α' i) :
    pairedAtlasIntegral c b α η μ C K=pairedAtlasIntegral c b α' η μ C K := by
  apply OrientedAtlasIntegral.integral_congr_ae
  intro i
  filter_upwards [h i] with y hy
  change wedgeAlgebraic (α i y) (η i y) b=wedgeAlgebraic (α' i y) (η i y) b
  rw [hy]

end ANNS.ExteriorPairing
