module

public import ANNS.ChapterIII.RankJumpStalk
public import ANNS.ChapterIII.CokernelFiber

/-! # ANNS III.2.13. The residue cokernel, its stalk and the obstruction to local freeness -/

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

namespace RankJump

open ProductBundle

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true
open Modules Descent Descent.Frame Twist.LocalCoordinates TensorStalk

variable {U : Opens ℂ} {z : ℂ}

attribute [local instance] PointFiber.fiberModule

theorem residue : QuotientStalk.IsResidue (S := Atlas.line.object) (0 : ℂ) φ := at_origin

theorem stalk_off (hz : z ≠ 0) : Subsingleton (stalk C z) :=
  QuotientStalk.zero_of_surjective φ z (off_origin hz)

def eval0 : PointFiber.fiber Atlas.line.object (0 : ℂ) L.sheaf ≃ₗ[ℂ] ℂ :=
  (L.formula_143 0).trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)

def stalk_origin :
    letI := QuotientStalk.scalars (S := Atlas.line.object) (0 : ℂ) C
    stalk C (0 : ℂ) ≃ₗ[ℂ] ℂ :=
  letI := QuotientStalk.scalars (S := Atlas.line.object) (0 : ℂ) C
  (QuotientStalk.complex (S := Atlas.line.object) (0 : ℂ) φ residue).symm.trans eval0

theorem stalk_origin_apply (u : stalk L.sheaf (0 : ℂ)) :
    letI := QuotientStalk.scalars (S := Atlas.line.object) (0 : ℂ) C
    stalk_origin (pointMap (0 : ℂ) (cokernel.π φ) u) = eval0 (Submodule.Quotient.mk u) := by
  let := QuotientStalk.scalars (S := Atlas.line.object) (0 : ℂ) C
  unfold stalk_origin
  rw [LinearEquiv.trans_apply]
  exact congrArg eval0 ((LinearEquiv.symm_apply_eq _).mpr
    (QuotientStalk.residue_mk (S := Atlas.line.object) (0 : ℂ) φ residue u).symm)

theorem representative (h : (0 : ℂ) ∈ U) (a : sec L.sheaf U) :
    letI := QuotientStalk.scalars (S := Atlas.line.object) (0 : ℂ) C
    stalk_origin (germ C h ((cokernel.π φ).val.app (Opposite.op U) a)) = (coeff a).val ⟨0,h⟩ := by
  let := QuotientStalk.scalars (S := Atlas.line.object) (0 : ℂ) C
  rw [← pointMap_germ,stalk_origin_apply,coeff_apply]
  exact congrFun (L.formula_143_germ ⟨0,h⟩ a) 0

def fiber_origin : PointFiber.fiber Atlas.line.object (0 : ℂ) C ≃ₗ[ℂ] ℂ :=
  (QuotientStalk.fiber (S := Atlas.line.object) (0 : ℂ) φ residue).symm.trans eval0

theorem fiber_dimension (z : ℂ) :
    Module.finrank ℂ (PointFiber.fiber Atlas.line.object z C) =
      if z = 0 then 1 else 0 := by
  by_cases hz : z = 0
  · subst z
    rw [fiber_origin.finrank_eq,Module.finrank_self,ite_eq_left rfl]
  · let := QuotientStalk.zero_fiber (S := Atlas.line.object) z φ (off_origin hz)
    rw [ite_eq_right hz,Module.finrank_zero_of_subsingleton]

theorem not_locally_free : ¬ Modules.FiniteLocallyFree C := by
  intro h
  have hc : IsLocallyConstant (fun z : ℂ ↦ Module.finrank ℂ
      (PointFiber.fiber Atlas.line.object z C)) :=
    PointFiber.locally_constant (S := Atlas.line.object) h
  have he := hc.apply_eq_of_preconnectedSpace 0 1
  simp [fiber_dimension] at he

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
