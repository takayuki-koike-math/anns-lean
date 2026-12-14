module

public import ANNS.ChapterI.BundleFormCoordinates

/-! # Global integration of genuine bundle-valued tangent forms

The determinant overlap law is proved from actual chart derivatives and fiber
trivializations. Only coordinate local L1 regularity, continuity of the dual
test form and its compact support are required for the global integral.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace Bundle MeasureTheory
open scoped Manifold ContDiff

namespace ANNS.SmoothBundle.CoordinateCover
open ExteriorPairing ChartTangentMaps

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    {r : ℕ} {B : M → Type*} [∀ x,NormedAddCommGroup (B x)]
    [∀ x,NormedSpace ℝ (B x)] [∀ x,NormedSpace ℂ (B x)] [∀ x,IsScalarTower ℝ ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := E) (r := r) B)
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (b : Module.Basis (ι ⊕ κ) ℝ E)
    (α : FormSection (E := E) (B := B) ι) (η : DualFormSection (E := E) (B := B) κ)

def pairedFormCoefficients : C.Index → E → ℂ :=
  pairedCoefficients b (C.formCoordinate α) (C.dualFormCoordinate η)

/-- Mixed cover changes: no coordinate-compatibility hypothesis is imposed on the forms. -/
theorem pairedFormCoefficients_mixed (D : CoordinateCover (E := E) (r := r) B)
    (j : C.Index) (k : D.Index) {y : E} (hy : y ∈ ((C.chart j).symm.trans (D.chart k)).source) :
    C.pairedFormCoefficients b α η j y=
      (fderiv ℝ ((C.chart j).symm.trans (D.chart k)) y).det •
        D.pairedFormCoefficients b α η k ((C.chart j).symm.trans (D.chart k) y) := by
  let e := (C.chart j).symm.trans (D.chart k)
  have hyD : e y ∈ (D.chart k).target := (D.chart k).map_source hy.2
  change wedgeAlgebraic (C.formCoordinate α j y) (C.dualFormCoordinate η j y) b=
    (fderiv ℝ e y).det • wedgeAlgebraic (D.formCoordinate α k (e y)) (D.dualFormCoordinate η k (e y)) b
  rw [C.pairedCoordinate_eq_intrinsic α η j hy.1,
    D.pairedCoordinate_eq_intrinsic α η k (y := e y) hyD]
  rw [inverseTangent_transition (C.chart j) (D.chart k) (C.chart_smooth j) (D.chart_smooth k) hy]
  change wedgeAlgebraic
      (((α ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y))).compContinuousLinearMap (fderiv ℝ e y))
      (((η ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y))).compContinuousLinearMap (fderiv ℝ e y)) b=_
  rw [wedge_pullback]
  have hb : (D.chart k).symm (e y)=(C.chart j).symm y := (D.chart k).left_inv hy.2
  rw [hb]
  exact OrientedTopForm.pullback_coefficient b
    (wedgeAlgebraic ((α ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y)))
      ((η ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (D.chart k) (e y))))
    (fderiv ℝ e y).toLinearMap

theorem pairedFormCoefficients_compatible :
    OrientedAtlasIntegral.Compatible C.chart (C.pairedFormCoefficients b α η) :=
  fun j k _ hy ↦ C.pairedFormCoefficients_mixed b α η C j k hy

theorem pairedFormCoefficients_supported (K : Set M) (hη : ∀ x ∉ K,η x=0) :
    OrientedAtlasIntegral.Supported C.chart K (C.pairedFormCoefficients b α η) := by
  intro j y _ hx
  have hz : C.dualFormCoordinate η j y=0 := by
    ext v z
    rw [C.dualFormCoordinate_apply,hη _ hx]
    rfl
  change wedgeAlgebraic (C.formCoordinate α j y) (C.dualFormCoordinate η j y) b=0
  rw [hz,← coefficient_eq_wedge]
  exact (coefficient b (C.formCoordinate α j y)).map_zero

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)

theorem pairedFormCoefficients_locallyIntegrable
    (hα : ∀ j,LocallyIntegrableOn (C.formCoordinate α j) (C.chart j).target μ)
    (hη : ∀ j,ContinuousOn (C.dualFormCoordinate η j) (C.chart j).target) (j : C.Index) :
    LocallyIntegrableOn (C.pairedFormCoefficients b α η j) (C.chart j).target μ :=
  locallyIntegrableOn_wedge b μ (C.chart j).open_target _ _ (hα j) (hη j)

variable [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [Measure.IsAddHaarMeasure μ] (O : OrientedAtlasIntegral.OrientedCover C.chart)

def formIntegral (K : Compacts M) : ℂ :=
  OrientedAtlasIntegral.integral C.chart μ O K (C.pairedFormCoefficients b α η)

theorem formIntegral_support_independent (K L : Compacts M)
    (hα : ∀ j,LocallyIntegrableOn (C.formCoordinate α j) (C.chart j).target μ)
    (hη : ∀ j,ContinuousOn (C.dualFormCoordinate η j) (C.chart j).target)
    (hK : ∀ x ∉ K,η x=0) (hL : ∀ x ∉ L,η x=0) :
    C.formIntegral b α η μ O K=C.formIntegral b α η μ O L :=
  OrientedAtlasIntegral.integral_support_independent C.chart μ O K L _
    (C.pairedFormCoefficients_locallyIntegrable b α η μ hα hη)
    (C.pairedFormCoefficients_supported b α η K hK)
    (C.pairedFormCoefficients_supported b α η L hL)
    (C.pairedFormCoefficients_compatible b α η)

theorem formIntegral_change_cover (D : CoordinateCover (E := E) (r := r) B)
    (P : OrientedAtlasIntegral.OrientedCover D.chart) (K : Compacts M)
    (hαC : ∀ j,LocallyIntegrableOn (C.formCoordinate α j) (C.chart j).target μ)
    (hηC : ∀ j,ContinuousOn (C.dualFormCoordinate η j) (C.chart j).target)
    (hαD : ∀ j,LocallyIntegrableOn (D.formCoordinate α j) (D.chart j).target μ)
    (hηD : ∀ j,ContinuousOn (D.dualFormCoordinate η j) (D.chart j).target)
    (hK : ∀ x ∉ K,η x=0)
    (hpos : ∀ i j y,y ∈ ((C.chart i).symm.trans (D.chart j)).source →
      0 < (fderiv ℝ ((C.chart i).symm.trans (D.chart j)) y).det) :
    C.formIntegral b α η μ O K=D.formIntegral b α η μ P K :=
  OrientedAtlasIntegral.integral_change_cover μ C.chart D.chart O P K _ _
    (C.pairedFormCoefficients_locallyIntegrable b α η μ hαC hηC)
    (D.pairedFormCoefficients_locallyIntegrable b α η μ hαD hηD)
    (C.pairedFormCoefficients_supported b α η K hK)
    (D.pairedFormCoefficients_supported b α η K hK) hpos
    (fun i j _ hy ↦ C.pairedFormCoefficients_mixed b α η D i j hy)

end ANNS.SmoothBundle.CoordinateCover
