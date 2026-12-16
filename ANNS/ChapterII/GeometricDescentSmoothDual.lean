module

public import ANNS.ChapterII.GeometricDescentHomBundle

/-! # ANNS II.3.103. The smooth dual section sheaf is naturally the sheaf dual. -/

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
variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

namespace Smooth
variable (F V H)

abbrev dualSections : Regular (Functions.smooth 𝓘(ℝ,H) S) (DualFiber V) := by
  letI : VectorBundle ℝ (F →L[ℂ] ℂ) (DualFiber V) :=
    realHom (F := F) (G := ℂ) (V := V) (W := Bundle.Trivial S ℂ)
  exact smoothSections (F →L[ℂ] ℂ) (DualFiber V) H

def paired :
    Duality (smoothSections F V H) (dualSections F V H) evaluation := by
  letI : VectorBundle ℝ (F →L[ℂ] ℂ) (DualFiber V) :=
    realHom (F := F) (G := ℂ) (V := V) (W := Bundle.Trivial S ℂ)
  letI : ContMDiffVectorBundle ∞ (F →L[ℂ] ℂ) (DualFiber V) 𝓘(ℝ,H) :=
    smoothHom (F := F) (G := ℂ) (H := H) (V := V) (W := Bundle.Trivial S ℂ)
  exact duality (familyCharts F V H (coordinates F))
    (familyCharts _ _ H (dualCoordinates (coordinates F)))

def dualIso : (dualSections F V H).sheaf ≅
    InternalHom.dual (smoothSections F V H).sheaf := (paired F V H).iso

theorem dualIso_apply (a : sec (dualSections F V H).sheaf U)
    (h : T ≤ U) (v : sec (smoothSections F V H).sheaf T) (x : T) :
    atPoint (Functions.smooth 𝓘(ℝ,H) S) x
      (InternalHom.eval ((dualIso F V H).hom.val.app (op U) a) h v) =
        (dualSections F V H).ev a ⟨x.val,h x.property⟩ ((smoothSections F V H).ev v x) :=
  (paired F V H).iso_apply a h v x

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
