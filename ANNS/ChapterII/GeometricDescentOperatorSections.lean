module

public import ANNS.ChapterII.GeometricDescentOperatorCoordinates
public import ANNS.ChapterII.GeometricDescentOperators
public import ANNS.ChapterII.GeometricDescentContinuousDual

/-! # ANNS II.3.103. The continuous Hom bundle and its natural sheaf of operators. -/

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

abbrev applyAt (x : S) (a : V x →L[ℂ] W x) (v : V x) := a v

def operators {P : Regular B V} {Q : Regular B W}
    {Z : Regular B (fun x ↦ V x →L[ℂ] W x)}
    {c : F ≃L[ℂ] (Fin r → ℂ)} {d : G ≃L[ℂ] (Fin s → ℂ)}
    (e : FamilyCharts P c) (f : FamilyCharts Q d) (g : FamilyCharts Z (operatorCoordinates c d)) :
    Operators P Q Z applyAt where
  patch := chartDomain (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x)
  mem i := mem_baseSet_trivializationAt _ _ i
  srcRank _ := r
  dstRank _ := s
  basis i := {
    e := shrinkChart (fun _ hx ↦ hx.1) (e.frame i)
    f := shrinkChart (fun _ hx ↦ hx.2) (f.frame i)
    g := g.frame i
    coord x hx a v := by
      let t := trivializationAt (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x) i
      change asMatrix ((g.frame i).read x a) *ᵥ (e.frame i).read x v = (f.frame i).read x _
      rw [e.read,f.read,g.read,operatorCoordinates_apply,t.continuousLinearMapAt_apply_of_mem ℂ hx]
      change d ((trivializationAt G W i).continuousLinearMapAt ℂ x
        (a ((trivializationAt F V i).symmL ℂ x ((trivializationAt F V i).continuousLinearMapAt ℂ x v)))) = _
      rw [(trivializationAt F V i).symmL_continuousLinearMapAt hx.1] }

namespace Continuous
variable (F V G W)

abbrev homSections := continuousSections (F →L[ℂ] G) (fun x ↦ V x →L[ℂ] W x)

def operatorFamily :
    Operators (continuousSections F V) (continuousSections G W) (homSections F V G W) applyAt :=
  operators (familyCharts F V (coordinates F)) (familyCharts G W (coordinates G))
    (familyCharts _ _ (operatorCoordinates (coordinates F) (coordinates G)))

def homIso : (homSections F V G W).sheaf ≅
    InternalHom.homSheaf (continuousSections F V).sheaf (continuousSections G W).sheaf :=
  (operatorFamily F V G W).iso

theorem homIso_apply (b : sec (homSections F V G W).sheaf U)
    (h : T ≤ U) (v : sec (continuousSections F V).sheaf T) (x : T) :
    (continuousSections G W).ev (InternalHom.atOpen ((homIso F V G W).hom.val.app (op U) b) h v) x =
      (homSections F V G W).ev b ⟨x.val,h x.property⟩ ((continuousSections F V).ev v x) :=
  (operatorFamily F V G W).iso_apply b h v x

end Continuous

end ANNS.ChapterII.Ringed.GeometricDescent
