module

public import ANNS.ChapterIII.TensorBundle
public import ANNS.ChapterIII.TensorSheafSwap
public import ANNS.ChapterII.GeometricDescentTensorOperators

/-! # ANNS III.2.12–14. Tensoring section sheaves, in the paper's order of factors. -/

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

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H s) W)] (Q : Presentation A W s)
    {b : ∀ x, V x →ₗ[ℂ] W x}

namespace Tensor

open scoped TensorProduct

open Modules

set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true

def iso : (Modules.tensor Q.sheaf).obj P.sheaf ≅ (bundle P Q).sheaf :=
  swap P.sheaf Q.sheaf ≪≫
    (HomBundle.family (Dual.bundle P).data Q).tensorIso (Dual.reverse P) ≪≫
    ((bundle P Q).data.sheafIso (operators P Q).data (asOperators P Q)).symm

theorem iso_pure {U : Opens X} (v : sec P.sheaf U) (w : sec Q.sheaf U) (y : U) :
    (bundle P Q).data.predicate.ev ((iso P Q).hom.val.app (Opposite.op U) (pureTensor v w)) y =
      (P.predicate.ev v y ⊗ₜ[ℂ] Q.predicate.ev w y) := by
  let H := HomBundle.family (Dual.bundle P).data Q
  let h := (bundle P Q).data.inverse (operators P Q).data
    (asOperators P Q).val (asOperators P Q).property
  let t := (H.tensorIso (Dual.reverse P)).hom.val.app (Opposite.op U) (pureTensor w v)
  change (bundle P Q).data.predicate.ev
    (((operators P Q).data.map (bundle P Q).data _ h).val.app (Opposite.op U)
      ((H.tensorIso (Dual.reverse P)).hom.val.app (Opposite.op U)
        ((swap P.sheaf Q.sheaf).hom.val.app (Opposite.op U) (pureTensor v w)))) y = _
  rw [swap_pure,(operators P Q).data.map_apply _ h]
  change (contract (W := W) P y.val).symm ((operators P Q).data.predicate.ev t y) = _
  apply (LinearEquiv.symm_apply_eq _).mpr
  apply LinearMap.ext
  intro a
  exact (H.tensorIso_apply (Dual.reverse P) w v y a).trans
    (pure (W := W) P (P.predicate.ev v y) (Q.predicate.ev w y) a).symm

end Tensor

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
