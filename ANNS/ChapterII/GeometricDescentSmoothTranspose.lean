module

public import ANNS.ChapterII.GeometricDescentTransposeFiber

/-! # ANNS II.3.103. Transposes on smooth sections and the resulting smooth map on the dual total spaces. -/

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

namespace Smooth
variable (u : (smoothSections F V H).sheaf ⟶ (smoothSections G W H).sheaf)

theorem transpose_section (z : sec (dualSections G W H).sheaf U) (x : U) :
    (dualSections F V H).ev (((paired F V H).transpose (paired G W H) u).val.app (op U) z) x =
      ((dualSections G W H).ev z x).comp ((smoothHomEquiv u).val x.val) :=
  (paired F V H).transpose_apply (paired G W H) u _ (fun v y ↦ smoothHomEquiv_apply u v y) z x

attribute [local instance] realHom smoothHom

def transposeMap :
    {t : ∀ x, DualFiber W x →L[ℂ] DualFiber V x //
      ContMDiff (𝓘(ℝ,H).prod 𝓘(ℝ,G →L[ℂ] ℂ)) (𝓘(ℝ,H).prod 𝓘(ℝ,F →L[ℂ] ℂ)) ∞
        (Splitting.bundleMap (G →L[ℂ] ℂ) (F →L[ℂ] ℂ) t)} :=
  smoothHomEquiv (H := H) (F := G →L[ℂ] ℂ) (G := F →L[ℂ] ℂ)
    (V := DualFiber W) (W := DualFiber V) ((paired F V H).transpose (paired G W H) u)

theorem transpose_fiber (x : S) (φ : DualFiber W x) :
    (transposeMap u).val x φ = φ.comp ((smoothHomEquiv u).val x) :=
  (paired F V H).transpose_fiber (paired G W H) u _ (fun v y ↦ smoothHomEquiv_apply u v y) _
    (fun v y ↦ smoothHomEquiv_apply (H := H) (F := G →L[ℂ] ℂ) (G := F →L[ℂ] ℂ)
      (V := DualFiber W) (W := DualFiber V) _ v y) x φ

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
