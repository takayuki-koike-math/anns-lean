module

public import ANNS.ChapterII.GeometricDescentDualFrames
public import ANNS.ChapterII.BundleSheafSmooth

/-! # ANNS II.3.103. The continuous dual section sheaf is naturally the sheaf dual. -/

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

namespace Continuous
variable (F V)

def familyCharts (c : F ≃L[ℂ] (Fin r → ℂ)) :
    FamilyCharts (continuousSections F V) c where
  frame i := ofTrivialization (trivializationAt F V i) c
    (fun _ _ hx hf l ↦ ((continuous_apply l).comp c.continuous).continuousAt.comp
      (continuous_read (e := trivializationAt F V i) hx hf))
    (fun v _ hx ↦ continuous_write (e := trivializationAt F V i) v hx)
  read _ _ _ := rfl

def paired :
    Duality (continuousSections F V)
      (continuousSections (F →L[ℂ] ℂ) (DualFiber V)) evaluation :=
  duality (familyCharts F V (coordinates F))
    (familyCharts _ _ (dualCoordinates (coordinates F)))

def dualIso : (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).sheaf ≅
    InternalHom.dual (continuousSections F V).sheaf := (paired F V).iso

theorem dualIso_apply
    (a : sec (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).sheaf U)
    (h : T ≤ U) (v : sec (continuousSections F V).sheaf T) (x : T) :
    atPoint (Functions.continuous S) x
      (InternalHom.eval ((dualIso F V).hom.val.app (op U) a) h v) =
        (continuousSections (F →L[ℂ] ℂ) (DualFiber V)).ev a ⟨x.val,h x.property⟩
          ((continuousSections F V).ev v x) :=
  (paired F V).iso_apply a h v x

end Continuous

variable [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ChartedSpace H S]
    [ContMDiffVectorBundle ∞ F V 𝓘(ℝ,H)]

namespace Smooth
variable (F V H)

def familyCharts (c : F ≃L[ℂ] (Fin r → ℂ)) :
    FamilyCharts (smoothSections F V H) c where
  frame i := ofTrivialization (trivializationAt F V i) c
    (fun _ x hx hf l ↦
      (((ContinuousLinearMap.proj l).comp c.toContinuousLinearMap).restrictScalars
        ℝ).contMDiff.contMDiffAt.comp x (smooth_read (H := H) (e := trivializationAt F V i) hx hf))
    (fun v _ hx ↦ smooth_write (H := H) (e := trivializationAt F V i) v hx)
  read _ _ _ := rfl

end Smooth

end ANNS.ChapterII.Ringed.GeometricDescent
