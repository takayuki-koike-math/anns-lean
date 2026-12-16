module

public import ANNS.ChapterII.GeometricDescentSmoothDual
public import ANNS.ChapterII.BundleSheafHom
public import ANNS.ChapterII.RankDescentTranspose

/-! # ANNS II.3.103. The geometric dual map, in the original fibers and compatible with the sheaf dual. -/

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
    {P : Regular B V} {Q : Regular B W}
    {D' : Regular B (DualFiber V)} {E' : Regular B (DualFiber W)}

namespace Duality
variable (a : Duality P D' evaluation) (b : Duality Q E' evaluation)

def transpose (u : P.sheaf ⟶ Q.sheaf) : E'.sheaf ⟶ D'.sheaf :=
  b.iso.hom ≫ InternalHom.dualMap u ≫ a.iso.inv

theorem natural (u : P.sheaf ⟶ Q.sheaf) :
    a.transpose b u ≫ a.iso.hom = b.iso.hom ≫ InternalHom.dualMap u := by
  simp [transpose]

theorem eval_transpose (u : P.sheaf ⟶ Q.sheaf) (z : sec E'.sheaf U) (h : T ≤ U)
    (v : sec P.sheaf T) (x : T) :
    D'.ev ((a.transpose b u).val.app (op U) z) ⟨x.val,h x.property⟩ (P.ev v x) =
      E'.ev z ⟨x.val,h x.property⟩ (Q.ev (u.val.app (op T) v) x) := by
  have he : a.iso.hom.val.app (op U) ((a.transpose b u).val.app (op U) z) =
      (InternalHom.dualMap u).val.app (op U) (b.iso.hom.val.app (op U) z) :=
    congrArg (fun f : E'.sheaf ⟶ InternalHom.dual P.sheaf ↦ f.val.app (op U) z)
      (a.natural b u)
  exact (a.iso_apply _ h v x).symm.trans
    ((congrArg (fun t ↦ atPoint B x (InternalHom.eval t h v)) he).trans
      (b.iso_apply z h (u.val.app (op T) v) x))

theorem transpose_apply (u : P.sheaf ⟶ Q.sheaf) (q : ∀ x, V x →L[ℂ] W x)
    (hq : ∀ {T : Opens S} (v : sec P.sheaf T) (x : T),
      Q.ev (u.val.app (op T) v) x = q x.val (P.ev v x))
    (z : sec E'.sheaf U) (x : U) :
    D'.ev ((a.transpose b u).val.app (op U) z) x = (E'.ev z x).comp (q x.val) := by
  apply ContinuousLinearMap.ext
  intro v
  let k : U ⊓ a.patch x.val ≤ a.patch x.val := inf_le_right
  let h : U ⊓ a.patch x.val ≤ U := inf_le_left
  let y : ↥(U ⊓ a.patch x.val) := ⟨x.val,x.property,a.mem x.val⟩
  let e := (a.basis x.val).e
  let t := e.constantSection k (e.read x.val v)
  have hv : P.ev t y = v := e.left x.val (a.mem x.val) v
  have he := a.eval_transpose b u z h t y
  rw [hq,hv] at he
  exact he

theorem transpose_id : a.transpose a (𝟙 _) = 𝟙 _ := by
  have he : InternalHom.dualMap (𝟙 P.sheaf) = 𝟙 _ :=
    (InternalHom.dualFunctor (space B)).map_id (op P.sheaf)
  simp [transpose,he]

end Duality

end ANNS.ChapterII.Ringed.GeometricDescent
