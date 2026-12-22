module

public import ANNS.ChapterI.FiniteCodimensionClosed

/-! # Hausdorffness and independence of the quotient topology on finite cohomology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
variable [IsUniformAddGroup E] [PolynormableSpace ℂ E]
variable [CompleteSpace E] [FirstCountableTopology E]
variable [Module ℝ E] [IsScalarTower ℝ ℂ E] [ContinuousSMul ℝ E]
variable [AddCommGroup F] [Module ℂ F] [UniformSpace F] [IsUniformAddGroup F]
variable [ContinuousSMul ℂ F] [T2Space F] [CompleteSpace F] [FirstCountableTopology F]
variable [PolynormableSpace ℂ F]
variable [Module ℝ F] [IsScalarTower ℝ ℂ F]

/-- Continuous coordinate functionals separate points in the module topology. -/
theorem module_hausdorff (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    let _ := moduleTopology ℂ V
    T2Space V := by
  let _ := moduleTopology ℂ V
  let : IsModuleTopology ℂ V := ⟨rfl⟩
  let e := (Module.finBasis ℂ V).equivFun
  exact T2Space.of_injective_continuous e.injective
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)

/-- I.6.55 identifies the intrinsic topology with *every* Fréchet quotient model.
    No continuity of the algebraic comparison or closedness of boundaries is assumed. -/
theorem quotient_model (b : E →L[ℂ] F) (e : (F ⧸ b.range) ≃ₗ[ℂ] V) :
    let _ := moduleTopology ℂ V
    IsClosed (b.range : Set F) ∧ T2Space (F ⧸ b.range) ∧
      Topology.IsQuotientMap (fun x : F ↦ e (b.range.mkQ x)) := by
  let _ := moduleTopology ℂ V
  let : IsModuleTopology ℂ V := ⟨rfl⟩
  let : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℂ V
  let : ContinuousNeg V := ⟨by
    exact ((continuous_id (X := V)).const_smul (-1 : ℂ)).congr fun x => neg_one_smul ℂ x⟩
  let : IsTopologicalAddGroup V := {}
  let : T2Space V := module_hausdorff V
  let : FiniteDimensional ℂ (F ⧸ b.range) := Module.Finite.equiv e.symm
  let : T2Space (F ⧸ b.range) := ANNS.FiniteCodimension.cokernel_t2_frechet b
  exact ⟨ANNS.FiniteCodimension.closed_range_frechet b, inferInstance,
    e.toContinuousLinearEquiv.toHomeomorph.isQuotientMap.comp b.range.isQuotientMap_mkQ⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre



