module

public import ANNS.ChapterIII.SmoothPairCoordinates

/-! # ANNS III.2.18. Smooth tensor products on the specified vector spaces. -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open scoped TensorProduct ComplexConjugate

namespace SmoothCoordinates

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {h : A.Pure n} (C : SmoothCoordinates h V r) (D : SmoothCoordinates h W s)

def tensor : SmoothCoordinates h (fun x ↦ V x ⊗[ℂ] W x) (r*s) where
  I := C.I × D.I
  U i := C.U i.1 ⊓ D.U i.2
  cover x := by
    obtain ⟨i,hi⟩ := C.cover x
    obtain ⟨j,hj⟩ := D.cover x
    exact ⟨(i,j),hi,hj⟩
  read i x := (pack r s).toLinearMap.comp (TensorProduct.map (C.read i.1 x) (D.read i.2 x))
  write i x := (TensorProduct.map (C.write i.1 x) (D.write i.2 x)).comp
    (pack r s).symm.toLinearMap
  left i x hx v := by
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
    induction v using TensorProduct.inductionOn with
    | tmul _ _ => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,C.left _ _ hx.1,D.left _ _ hx.2]
    | add _ _ hu hv => rw [map_add,map_add,hu,hv]
  right i x hx v := by
    have he (u : H r ⊗[ℂ] H s) : TensorProduct.map (C.read i.1 x) (D.read i.2 x)
        (TensorProduct.map (C.write i.1 x) (D.write i.2 x) u) = u := by
      induction u using TensorProduct.inductionOn with
      | tmul _ _ => rw [TensorProduct.map_tmul,TensorProduct.map_tmul,C.right _ _ hx.1,D.right _ _ hx.2]
      | add _ _ ha hb => rw [map_add,map_add,ha,hb]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,he,LinearEquiv.apply_symm_apply]
  smooth i j _ hi hj v :=
    C.tensor_smooth D i.1 j.1 i.2 j.2 hi.1 hj.1 hi.2 hj.2 ((pack r s).symm v)

theorem read_pure (i : C.I) (j : D.I) (v : V x) (w : W x) :
    (C.tensor D).read (i,j) x (v ⊗ₜ[ℂ] w) = pack r s (C.read i x v ⊗ₜ[ℂ] D.read j x w) :=
  congrArg (pack r s) (TensorProduct.map_tmul _ _ _ _)

end SmoothCoordinates

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
