module

public import ANNS.ChapterII.BundleSheafModule

/-! # ANNS II.3.108. Coordinates of sections over every subopen of a bundle chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

open scoped Classical
variable {P : Regular B V} {I : Type}

structure BasisChart (P : Regular B V) (U : Opens S) (I : Type) where
  read : ∀ x, V x →ₗ[ℂ] (I → ℂ)
  write : ∀ x, (I → ℂ) →ₗ[ℂ] V x
  left : ∀ x ∈ U, Function.LeftInverse (write x) (read x)
  right : ∀ x ∈ U, Function.RightInverse (write x) (read x)
  good : ∀ f x, x ∈ U → P.good f x → ∀ i, B.good (fun z ↦ read z (f z) i) x
  constant : ∀ v x, x ∈ U → P.good (fun z ↦ write z v) x

def Framed (P : Regular B V) : Prop :=
  ∀ x : S, ∃ U : Opens S, x ∈ U ∧ ∃ I : Type, Finite I ∧ Nonempty (BasisChart P U I)

namespace BasisChart
variable (e : BasisChart P U I)

def readSection (h : T ≤ U) (s : sec P.sheaf T) (i : I) : B.ring T := by
  refine ⟨fun x ↦ e.read x.val (P.ev s x) i,?_⟩
  intro x
  obtain ⟨D,hD,k,f,hf⟩ := (show P.sections T from s).property x
  refine ⟨D,hD,k,fun z ↦ e.read z (f z) i,fun y ↦ ?_⟩
  exact ⟨e.good f y.val (h (k.le y.property)) (hf y).1 i,
    congrArg (fun a ↦ e.read y.val a i) (hf y).2⟩

def readMap (h : T ≤ U) : sec P.sheaf T →ₗ[B.ring T] (I → B.ring T) where
  toFun := e.readSection h
  map_add' a b := by
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_add (e.read x.val) (P.ev a x) (P.ev b x)) i
  map_smul' r a := by
    funext i
    apply Subtype.ext
    funext x
    exact congrFun (map_smul (e.read x.val) (r.val x) (P.ev a x)) i

def constantSection (h : T ≤ U) (v : I → ℂ) : sec P.sheaf T :=
  P.sectionOf (fun z ↦ e.write z v) (fun x hx ↦ e.constant v x (h hx))

theorem read_constant (h : T ≤ U) (v : I → ℂ) (i : I) (x : T) :
    (e.readMap h (e.constantSection h v) i).val x = v i :=
  congrFun (e.right x.val (h x.property) v) i

theorem read_injective (h : T ≤ U) : Function.Injective (e.readMap h) := by
  intro a b he
  apply P.ext
  intro x
  apply (e.left x.val (h x.property)).injective
  funext i
  exact congrArg (fun c : I → B.ring T ↦ (c i).val x) he

end BasisChart

end ANNS.ChapterII.Ringed.BundleSections
