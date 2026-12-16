module

public import ANNS.ChapterII.GeometricDescentOperatorSections
public import ANNS.ChapterII.GeometricDescentSmoothTranspose

/-! # ANNS II.3.103. Sections of the smooth complex Hom bundle over a real manifold. -/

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
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]
variable [NormedSpace ℝ G] [IsScalarTower ℝ ℂ G]
    [∀ x, Module ℝ (W x)] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W 𝓘(ℝ,H)]
variable [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
variable [∀ x, ContinuousSMul ℝ (W x)] [∀ x, IsScalarTower ℝ ℂ (W x)]

namespace Smooth
variable (F V G W H)

attribute [local instance] realHom smoothHom

abbrev homSections := smoothSections (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x) H

def operatorFamily :
    Operators (smoothSections F V H) (smoothSections G W H) (homSections F V G W H) applyAt :=
  operators (familyCharts F V H (coordinates F)) (familyCharts G W H (coordinates G))
    (familyCharts _ _ H (operatorCoordinates (coordinates F) (coordinates G)))

def homIso : (homSections F V G W H).sheaf ≅
    InternalHom.homSheaf (smoothSections F V H).sheaf (smoothSections G W H).sheaf :=
  (operatorFamily F V G W H).iso

theorem homIso_apply (b : sec (homSections F V G W H).sheaf U)
    (h : T ≤ U) (v : sec (smoothSections F V H).sheaf T) (x : T) :
    (smoothSections G W H).ev (InternalHom.atOpen ((homIso F V G W H).hom.val.app (op U) b) h v) x =
      (homSections F V G W H).ev b ⟨x.val,h x.property⟩ ((smoothSections F V H).ev v x) :=
  (operatorFamily F V G W H).iso_apply b h v x

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
