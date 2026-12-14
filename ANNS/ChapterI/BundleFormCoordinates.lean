module

public import ANNS.ChapterI.ChartTangentMaps
public import ANNS.ChapterI.SmoothBundleCover
public import ANNS.ChapterI.PairedAtlasIntegral

/-! # Coordinates of genuine tangent forms with bundle coefficients

The inputs are dependent forms on the actual tangent space and coefficient
fiber at each point. Coordinates use actual inverse-chart derivatives and
bundle trivializations. The dual frame is the actual inverse fiber map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology Bundle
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

abbrev FormSection (ι : Type*) := ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^ι]→L[ℝ] B x

abbrev DualFormSection (κ : Type*) :=
  ∀ x : M,TangentSpace 𝓘(ℝ,E) x [⋀^κ]→L[ℝ] (B x →L[ℂ] ℂ)

def formCoordinate (α : FormSection (E := E) (B := B) ι) (j : C.Index) (y : E) :
    Form E (Fin r → ℂ) ι :=
  (((C.trivialization j).continuousLinearMapAt ℂ ((C.chart j).symm y)).restrictScalars ℝ).compContinuousAlternatingMap
    ((α ((C.chart j).symm y)).compContinuousLinearMap
      (inverseTangent (C.chart j) y))

def dualCoordinateMap (j : C.Index) (x : M) :
    (B x →L[ℂ] ℂ) →L[ℂ] ((Fin r → ℂ) →L[ℂ] ℂ) :=
  (ContinuousLinearMap.compL ℂ (Fin r → ℂ) (B x) ℂ).flip ((C.trivialization j).symmL ℂ x)

def dualFormCoordinate (η : DualFormSection (E := E) (B := B) κ) (j : C.Index) (y : E) :
    Form E ((Fin r → ℂ) →L[ℂ] ℂ) κ :=
  ((C.dualCoordinateMap j ((C.chart j).symm y)).restrictScalars ℝ).compContinuousAlternatingMap
    ((η ((C.chart j).symm y)).compContinuousLinearMap
      (inverseTangent (C.chart j) y))

omit [Fintype ι] [DecidableEq ι] in
theorem formCoordinate_apply (α : FormSection (E := E) (B := B) ι)
    (j : C.Index) (y : E) (v : ι → E) :
    C.formCoordinate α j y v=(C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
      (α ((C.chart j).symm y) (inverseTangent (C.chart j) y ∘ v)) := rfl

omit [∀ x,IsScalarTower ℝ ℂ (B x)] [∀ x,NormedSpace ℝ (B x)] [Fintype κ] [DecidableEq κ] in
theorem dualFormCoordinate_apply (η : DualFormSection (E := E) (B := B) κ)
    (j : C.Index) (y : E) (v : κ → E) (z : Fin r → ℂ) :
    C.dualFormCoordinate η j y v z=η ((C.chart j).symm y)
      (inverseTangent (C.chart j) y ∘ v) ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y) z) := rfl

/-- The actual fiber and inverse-dual trivializations cancel in the exterior pairing. -/
theorem pairedCoordinate_eq_intrinsic (α : FormSection (E := E) (B := B) ι)
    (η : DualFormSection (E := E) (B := B) κ) (j : C.Index) {y : E}
    (hy : y ∈ (C.chart j).target) (v : ι ⊕ κ → E) :
    wedgeAlgebraic (C.formCoordinate α j y) (C.dualFormCoordinate η j y) v=
      wedgeAlgebraic
        ((α ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (C.chart j) y))
        ((η ((C.chart j).symm y)).compContinuousLinearMap (inverseTangent (C.chart j) y)) v := by
  simp only [← coefficient_eq_wedge,coefficient,sum_apply,smul_apply,
    ContinuousLinearMap.bilinearComp_apply,ContinuousLinearMap.apply_apply,evaluate]
  apply Finset.sum_congr rfl
  intro σ _
  change Equiv.Perm.sign σ.out •
    η ((C.chart j).symm y) (fun k ↦ inverseTangent (C.chart j) y (v (σ.out (Sum.inr k))))
      ((C.trivialization j).symmₗ ℂ ((C.chart j).symm y)
        ((C.trivialization j).linearMapAt ℂ ((C.chart j).symm y)
          (α ((C.chart j).symm y) (fun i ↦ inverseTangent (C.chart j) y (v (σ.out (Sum.inl i)))))))=_
  rw [(C.trivialization j).symmₗ_linearMapAt (C.source_subset j ((C.chart j).map_target hy))]
  rfl

end ANNS.SmoothBundle.CoordinateCover
