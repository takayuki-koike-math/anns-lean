module

public import ANNS.ChapterII.GeometricDescentTensorOperators
public import ANNS.ChapterII.GeometricDescentSmoothOperators

/-! # ANNS II.3.103. Evaluation of a simple tensor as a rank-one bundle operator. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open scoped Bundle
open FiberBundle
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, TopologicalSpace (V x)]
    [∀ x, Module ℂ (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] [VectorBundle ℂ F V]
variable [FiniteDimensional ℂ F]
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace G W)]
    [FiberBundle G W] [VectorBundle ℂ G W] [FiniteDimensional ℂ G]
variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]

namespace Continuous
variable (F V G W)

def tensorIso :
    (Modules.tensor (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).sheaf).obj (continuousSections G W).sheaf ≅ (homSections F V G W).sheaf :=
  (operatorFamily F V G W).tensorIso (paired F V)

theorem tensorIso_apply (w : sec (continuousSections G W).sheaf U)
    (φ : sec (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).sheaf U) (x : U) (v : V x.val) :
    (homSections F V G W).ev ((tensorIso F V G W).hom.val.app (op U) (pureTensor w φ)) x v =
      (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).ev φ x v • (continuousSections G W).ev w x :=
  (operatorFamily F V G W).tensorIso_apply (paired F V) w φ x v

end Continuous

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
variable [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,H)]
variable [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]

namespace Smooth
variable (F V G W H)

def tensorIso :
    (Modules.tensor (dualSections F V H).sheaf).obj (smoothSections G W H).sheaf ≅ (homSections F V G W H).sheaf :=
  (operatorFamily F V G W H).tensorIso (paired F V H)

theorem tensorIso_apply (w : sec (smoothSections G W H).sheaf U)
    (φ : sec (dualSections F V H).sheaf U) (x : U) (v : V x.val) :
    (homSections F V G W H).ev ((tensorIso F V G W H).hom.val.app (op U) (pureTensor w φ)) x v =
      (dualSections F V H).ev φ x v • (smoothSections G W H).ev w x :=
  (operatorFamily F V G W H).tensorIso_apply (paired F V H) w φ x v

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
