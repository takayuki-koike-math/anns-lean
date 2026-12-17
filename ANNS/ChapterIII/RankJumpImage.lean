module

public import ANNS.ChapterIII.RankJumpDivision
public import ANNS.ChapterII.PointFiberDimension

/-! # ANNS III.2.13. The kernel, the image, and the vanishing inclusion on the special fiber -/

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

theorem kernel_zero : IsZero (kernel φ) := isZero_kernel_of_mono φ

theorem scalar_kernel_zero : IsZero (kernel scalarMap) := by
  unfold scalarMap
  exact isZero_kernel_of_mono _

def factor : L.sheaf ≅ Abelian.image φ := asIso (Abelian.factorThruImage φ)

theorem factor_ι : factor.hom ≫ Abelian.image.ι φ = φ := Abelian.image.fac φ

def image_scalars : Abelian.image φ ≅ O := factor.symm ≪≫ lineIso Atlas.line

theorem image_rank : Modules.Rank (Abelian.image φ) 1 :=
  RankDescent.rank_of_iso factor.symm L.locally_free

theorem fiber_action (x : ℂ) (u : PointFiber.fiber Atlas.line.object x L.sheaf) :
    L.formula_143 x (PointFiber.fiberMap (S := Atlas.line.object) x φ u) =
      multiply x (L.formula_143 x u) :=
  L.formula_143_linear L multiply_hol x u

theorem fiber_zero : PointFiber.fiberMap (S := Atlas.line.object) (0 : ℂ) φ = 0 := by
  apply LinearMap.ext
  intro u
  apply (L.formula_143 0).injective
  rw [fiber_action,LinearMap.zero_apply,map_zero]
  simp [multiply]

theorem inclusion_zero :
    PointFiber.fiberMap (S := Atlas.line.object) (0 : ℂ) (Abelian.image.ι φ) = 0 := by
  let F := PointFiber.functor (S := Atlas.line.object) (0 : ℂ)
  have he : F.map φ = 0 := by
    change ModuleCat.ofHom (PointFiber.fiberMap (S := Atlas.line.object) (0 : ℂ) φ) = _
    rw [fiber_zero]
    rfl
  have hi : F.map (Abelian.image.ι φ) = 0 := by
    apply (cancel_epi (F.map factor.hom)).mp
    rw [← F.map_comp,factor_ι,he,comp_zero]
  exact congrArg ModuleCat.Hom.hom hi

theorem fiber_kernel_nonzero :
    ∃ u : PointFiber.fiber Atlas.line.object (0 : ℂ) L.sheaf, u ≠ 0 ∧
      PointFiber.fiberMap (S := Atlas.line.object) (0 : ℂ) φ u = 0 := by
  let v : H 1 := fun _ ↦ 1
  refine ⟨(L.formula_143 0).symm v,fun h ↦ ?_,by rw [fiber_zero]; rfl⟩
  have he := congrArg (L.formula_143 0) h
  rw [LinearEquiv.apply_symm_apply,map_zero] at he
  exact one_ne_zero (congrFun he 0)

end RankJump

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
