module

public import ANNS.ChapterII.GeometricDescentDualCoordinates

/-! # ANNS II.3.103. Construct dual frames in the native Hom bundle. -/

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

def shrinkChart {P : Regular B V} (h : T ≤ U) (e : BasisChart P U (Fin r)) :
    BasisChart P T (Fin r) where
  read := e.read
  write := e.write
  left x hx := e.left x (h hx)
  right x hx := e.right x (h hx)
  good f x hx := e.good f x (h hx)
  constant v x hx := e.constant v x (h hx)

abbrev chartDomain (F : Type) [NormedAddCommGroup F]
    (V : S → Type) [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
    [FiberBundle F V] (i : S) : Opens S :=
  ⟨(trivializationAt F V i).baseSet,(trivializationAt F V i).open_baseSet⟩

structure FamilyCharts (P : Regular B V) (c : F ≃L[ℂ] (Fin r → ℂ)) where
  frame : ∀ i, BasisChart P (chartDomain F V i) (Fin r)
  read : ∀ i x (v : V x), (frame i).read x v =
    c ((trivializationAt F V i).continuousLinearMapAt ℂ x v)

def duality {P : Regular B V} {Q : Regular B (DualFiber V)} {c : F ≃L[ℂ] (Fin r → ℂ)}
    (a : FamilyCharts P c) (d : FamilyCharts Q (dualCoordinates c)) :
    Duality P Q evaluation where
  patch := chartDomain (F →L[ℂ] ℂ) (DualFiber V)
  mem i := mem_baseSet_trivializationAt _ _ i
  rank _ := r
  basis i := {
    e := shrinkChart (fun _ hx ↦ hx.1) (a.frame i)
    f := d.frame i
    eval_eq x hx b v := by
      change (d.frame i).read x b ⬝ᵥ (a.frame i).read x v = _
      rw [a.read i x v,d.read i x b,dualCoordinates_pair]
      exact dual_coord i x hx.1 b v }

end ANNS.ChapterII.Ringed.GeometricDescent
