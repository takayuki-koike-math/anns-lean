module

public import ANNS.ChapterII.GeometricDescentNativeTensor
public import ANNS.ChapterII.InternalHomRestricted

/-! # ANNS II.3.103. Geometric sections on each open and the morphisms of the corresponding restricted modules. -/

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

variable {V W : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, TopologicalSpace (V x)] [∀ x, TopologicalSpace (W x)]
    [∀ x, IsTopologicalAddGroup (W x)] [∀ x, ContinuousSMul ℂ (W x)]
    {P : Regular B V} {Q : Regular B W}
    {Z : Regular B (fun x ↦ V x →L[ℂ] W x)}
namespace Operators
variable (a : Operators P Q Z applyAt)

def global : (P.sheaf ⟶ Q.sheaf) ≃ sec Z.sheaf ⊤ :=
  (InternalHom.globals _ _).trans (localIso a.iso.symm ⊤).toEquiv

theorem global_apply (u : P.sheaf ⟶ Q.sheaf) (v : sec P.sheaf T) (x : T) :
    Z.ev (a.global u) ⟨x.val,trivial⟩ (P.ev v x) = Q.ev (u.val.app (op T) v) x := by
  have he : a.iso.hom.val.app (op ⊤) (a.global u) = InternalHom.globals _ _ u :=
    (localIso a.iso ⊤).apply_symm_apply _
  refine (a.iso_apply (a.global u) le_top v x).symm.trans ?_
  rw [he]
  rfl

theorem global_fiber (u : P.sheaf ⟶ Q.sheaf) (q : ∀ x, V x →L[ℂ] W x)
    (hq : ∀ {T : Opens S} (v : sec P.sheaf T) (x : T),
      Q.ev (u.val.app (op T) v) x = q x.val (P.ev v x))
    (x : S) :
    Z.ev (a.global u) ⟨x,trivial⟩ = q x := by
  apply ContinuousLinearMap.ext
  intro v
  let e := (a.basis x).e
  let t := e.constantSection (le_refl (a.patch x)) (e.read x v)
  let y : a.patch x := ⟨x,a.mem x⟩
  have hv : P.ev t y = v := e.left x (a.mem x) v
  have he := a.global_apply u t y
  rw [hq,hv] at he
  exact he


def overEquiv (U : Opens S) : (P.sheaf.over U ⟶ Q.sheaf.over U) ≃ sec Z.sheaf U :=
  (InternalHom.localHom P.sheaf Q.sheaf U).trans (localIso a.iso.symm U).toEquiv

theorem over_apply (u : P.sheaf.over U ⟶ Q.sheaf.over U) (h : T ≤ U)
    (v : sec P.sheaf T) (x : T) :
    Z.ev (a.overEquiv U u) ⟨x.val,h x.property⟩ (P.ev v x) =
      Q.ev (u.val.app (op (InternalHom.under (X := space B) h)) v) x := by
  have he : a.iso.hom.val.app (op U) (a.overEquiv U u) = InternalHom.localHom P.sheaf Q.sheaf U u :=
    (localIso a.iso U).apply_symm_apply _
  refine (a.iso_apply (a.overEquiv U u) h v x).symm.trans ?_
  rw [he,InternalHom.localHom_apply]

variable {Y : S → Type} [∀ x, AddCommGroup (Y x)] [∀ x, Module ℂ (Y x)]
    [∀ x, TopologicalSpace (Y x)] [∀ x, IsTopologicalAddGroup (Y x)] [∀ x, ContinuousSMul ℂ (Y x)]
    {N : Regular B Y} {Z' : Regular B (fun x ↦ W x →L[ℂ] Y x)}
    {Z'' : Regular B (fun x ↦ V x →L[ℂ] Y x)}
    (b : Operators Q N Z' applyAt) (c : Operators P N Z'' applyAt)

theorem over_comp (u : P.sheaf.over U ⟶ Q.sheaf.over U)
    (w : Q.sheaf.over U ⟶ N.sheaf.over U) (x : U) :
    Z''.ev (c.overEquiv U (u ≫ w)) x = (Z'.ev (b.overEquiv U w) x).comp (Z.ev (a.overEquiv U u) x) := by
  apply ContinuousLinearMap.ext
  intro v
  let e := (a.basis x.val).e
  let h : U ⊓ a.patch x.val ≤ U := inf_le_left
  let k : U ⊓ a.patch x.val ≤ a.patch x.val := inf_le_right
  let y : ↥(U ⊓ a.patch x.val) := ⟨x.val,x.property,a.mem x.val⟩
  let t := e.constantSection k (e.read x.val v)
  have hv : P.ev t y = v := e.left x.val (a.mem x.val) v
  change Z''.ev _ ⟨y.val,h y.property⟩ v =
    Z'.ev _ ⟨y.val,h y.property⟩ (Z.ev _ ⟨y.val,h y.property⟩ v)
  rw [← hv,a.over_apply u h,b.over_apply w h,c.over_apply _ h]
  rfl

end Operators

end ANNS.ChapterII.Ringed.GeometricDescent
