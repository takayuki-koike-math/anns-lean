module

public import ANNS.ChapterIII.SliceCoordinates
public import ANNS.ChapterIII.BiholomorphicGerm

/-! # ANNS III.2.7. Independence of the scalar differentials and submersivity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas
namespace Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

theorem independent_iff (D : H n →L[ℂ] H r) :
    LinearIndependent ℂ (fun j : Fin r ↦
      (LinearMap.proj j : H r →ₗ[ℂ] ℂ).comp D.toLinearMap) ↔ Function.Surjective D := by
  let b := (Pi.basisFun ℂ (Fin r)).dualBasis
  have he : (fun j : Fin r ↦ (LinearMap.proj j : H r →ₗ[ℂ] ℂ).comp D.toLinearMap) =
      D.toLinearMap.dualMap ∘ b := by
    funext j
    apply LinearMap.ext
    intro v
    change D v j = (Pi.basisFun ℂ (Fin r)).dualBasis j (D v)
    rw [Module.Basis.dualBasis_apply,Pi.basisFun_repr]
  rw [he]
  refine Iff.trans ?_ (LinearMap.dualMap_injective_iff (f := D.toLinearMap))
  exact ⟨LinearMap.injective_of_linearIndependent b.span_eq,
    fun hi ↦ b.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hi)⟩

theorem independent_differentials {f : H n → H r} {z : H n} (hf : DifferentiableAt ℂ f z) :
    LinearIndependent ℂ (fun j : Fin r ↦
      (fderiv ℂ (fun w ↦ f w j) z).toLinearMap) ↔ Function.Surjective (fderiv ℂ f z) := by
  rw [← independent_iff]
  apply iff_of_eq
  congr 1
  funext j
  let P : H r →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hd := P.hasFDerivAt.comp z hf.hasFDerivAt
  exact congrArg ContinuousLinearMap.toLinearMap hd.fderiv

end Slice

end ANNS.ChapterIII.ComplexGeometry
