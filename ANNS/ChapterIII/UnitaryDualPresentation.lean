module

public import ANNS.ChapterIII.UnitaryPresentation
public import ANNS.ChapterIII.DualTransition
public import ANNS.ChapterIII.TrivialPresentation
public import ANNS.ChapterIII.SerreBundleDuality

/-! # ANNS III.2.124. Flat dual transition matrices and the scalar self-duality -/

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

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace IsUnitaryFlat
variable {P} (u : P.IsUnitaryFlat)


include u in
theorem dual : (Dual.bundle P).data.IsUnitaryFlat := by
  intro i j
  let s : P.overlap i j → P.overlap j i := fun y ↦ ⟨y.val,y.property.2,y.property.1⟩
  have hs : Continuous s := continuous_subtypeVal.subtype_mk _
  have he : (fun x : (Dual.bundle P).data.overlap i j ↦
      ((Dual.bundle P).data.transition i j x.val).val) =
      fun x : P.overlap i j ↦ (P.transition j i (s x).val).valᵀ :=
    funext fun x ↦ Dual.transpose P (i := i) (j := j) x.property.1 x.property.2
  rw [he]
  refine ⟨fun S ↦ ((u j i).1 (Matrix.transpose ⁻¹' S)).preimage hs,fun x ↦ ?_⟩
  rw [congrFun he x]
  exact Matrix.transpose_mem_unitaryGroup_iff.mpr ((u j i).2 (s x))

theorem trivial (A : Atlas X) (r : ℕ) : (ProductBundle.bundle A r).IsUnitaryFlat := by
  let E := ProductBundle.bundle A r
  intro i j
  have e : (fun x : E.overlap i j ↦ (E.transition i j x.val).val) =
      fun _ ↦ (1 : Matrix (Fin r) (Fin r) ℂ) := by
    funext x
    ext k l
    have he := congrFun (E.transition_apply (i := i) (j := j)
      x.property.1 x.property.2 (Pi.single l 1)) k
    simpa [E,ProductBundle.read,ProductBundle.write,Matrix.one_apply,Pi.single_apply] using he
  rw [e]
  refine ⟨IsLocallyConstant.const 1,fun x ↦ ?_⟩
  rw [congrFun e x]
  exact OneMemClass.one_mem _

def scalarPartners (A : Atlas X) :
    Partners (ProductBundle.bundle A 1) (ProductBundle.bundle A 1) where
  pair _ := LinearMap.mk₂ ℂ (fun z w : H 1 ↦ z 0 * w 0)
    (fun _ _ _ ↦ add_mul _ _ _) (fun _ _ _ ↦ mul_assoc _ _ _)
    (fun _ _ _ ↦ mul_add _ _ _) (fun _ _ _ ↦ mul_left_comm _ _ _)
  local_pair x := ⟨(),(),mem_univ x,mem_univ x,fun _ _ _ v w ↦ by
    simp [ProductBundle.read,dotProduct]⟩

end IsUnitaryFlat

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
