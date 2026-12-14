module

public import ANNS.ChapterI.FlatPrimalScalarDifferential

/-! # Degree-zero cycles in the constructed flat frame

This is the original kernel of the native connection, identified with
the actual scalar closed zero-forms component by component.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle
open scoped ContDiff Manifold

namespace ANNS.CousinData.Cocycle
open BundleConnection

variable {ι E M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [Group G] [TopologicalSpace G]
    {r : ℕ} [DistribMulAction G (Fin r → ℂ)] [SMulCommClass G ℂ (Fin r → ℂ)]
    [ContinuousSMul G (Fin r → ℂ)] (c : Cocycle ι M G) (hc : c.IsFlat)
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin r → ℂ) (c.NativeFiber (F := Fin r → ℂ) hc))
    (D : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

def scalarZeroCyclesEquiv : FlatPrimalDeRham.cycles c hc A 0 ≃ₗ[ℂ]
    (Fin r → ManifoldDeRham.cycles D 0) where
  toFun α i := ⟨c.scalarComponentsEquiv hc A D 0 α.val i,by
    change ManifoldDeRham.d D 0 (c.scalarComponentsEquiv hc A D 0 α.val i)=0
    have he := congrFun (c.scalarComponentsEquiv_d hc A D 0 α.val) i
    rw [α.property,map_zero] at he
    exact he.symm⟩
  invFun β := ⟨(c.scalarComponentsEquiv hc A D 0).symm (fun i ↦ (β i).val),by
    change FlatPrimalDeRham.d c hc A 0 ((c.scalarComponentsEquiv hc A D 0).symm (fun i ↦ (β i).val))=0
    apply (c.scalarComponentsEquiv hc A D 1).injective
    rw [c.scalarComponentsEquiv_d,LinearEquiv.apply_symm_apply,map_zero]
    funext i
    exact (β i).property⟩
  left_inv α := by
    apply Subtype.ext
    exact (c.scalarComponentsEquiv hc A D 0).symm_apply_apply α.val
  right_inv β := by
    funext i
    apply Subtype.ext
    exact congrFun ((c.scalarComponentsEquiv hc A D 0).apply_symm_apply (fun j ↦ (β j).val)) i
  map_add' α β := by
    funext i
    apply Subtype.ext
    exact congrFun ((c.scalarComponentsEquiv hc A D 0).map_add α.val β.val) i
  map_smul' z α := by
    funext i
    apply Subtype.ext
    exact congrFun ((c.scalarComponentsEquiv hc A D 0).map_smul z α.val) i

end ANNS.CousinData.Cocycle
