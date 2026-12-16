module

public import ANNS.ChapterII.GeometricDescentPairing
public import ANNS.ChapterII.RankDescentEvaluation

/-! # ANNS II.3.103. The section sheaf of a dual bundle represents sheaf duality, with no uniform rank bound. -/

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

open InternalHom (dual eval)
variable {V W : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular B W} {pair : ∀ x, W x → V x → ℂ}

structure Duality (P : Regular B V) (Q : Regular B W) (pair : ∀ x, W x → V x → ℂ) where
  patch : S → Opens S
  mem : ∀ x, x ∈ patch x
  rank : S → ℕ
  basis : ∀ x, Paired P Q pair (patch x) (rank x)

namespace Duality
variable (a : Duality P Q pair)

theorem cover : iSup a.patch = ⊤ :=
  top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,a.mem x⟩)

def matching : LocalMap Q.sheaf (dual P.sheaf) a.patch where
  map i _ h := ((a.basis i).pairing h).toLinearMap
  natural i _ _ h k b := (a.basis i).res_pairing h k b
  agree i j _ h k b := (a.basis i).agree (a.basis j) h k b

def iso : Q.sheaf ≅ dual P.sheaf :=
  a.matching.iso a.cover (fun i _ h ↦ ((a.basis i).pairing h).bijective)

theorem iso_apply (b : sec Q.sheaf U) (h : T ≤ U) (v : sec P.sheaf T) (x : T) :
    atPoint B x (eval (a.iso.hom.val.app (op U) b) h v) =
      pair x.val (Q.ev b ⟨x.val,h x.property⟩) (P.ev v x) := by
  let L := T ⊓ a.patch x.val
  let k : L ≤ T := inf_le_left
  let l : L ≤ a.patch x.val := inf_le_right
  let y : L := ⟨x.val,x.property,a.mem x.val⟩
  have he : resM (k.trans h) (a.iso.hom.val.app (op U) b) =
      (a.basis x.val).pairing l (resM (k.trans h) b) :=
    a.matching.formula a.cover b x.val (k.trans h) l
  change atPoint B y (resR k (eval (a.iso.hom.val.app (op U) b) h v)) = _
  rw [InternalHom.eval_res]
  change atPoint B y (eval (resM (k.trans h) (a.iso.hom.val.app (op U) b)) le_rfl
    (resM k v)) = _
  rw [he,(a.basis x.val).pairing_apply]
  rfl

open scoped TensorProduct in
theorem tensor_apply (b : sec Q.sheaf U) (v : sec P.sheaf U) (x : U) :
    atPoint B x (InternalHom.tensorEval P.sheaf U
      (v ⊗ₜ[R (space B) U] (a.iso.hom.val.app (op U) b))) =
        pair x.val (Q.ev b x) (P.ev v x) :=
  a.iso_apply b le_rfl v x

theorem unique {u : Q.sheaf ⟶ dual P.sheaf}
    (hu : ∀ {U T : Opens S} (b : sec Q.sheaf U) (h : T ≤ U) (v : sec P.sheaf T) (x : T),
      atPoint B x (eval (u.val.app (op U) b) h v) =
        pair x.val (Q.ev b ⟨x.val,h x.property⟩) (P.ev v x)) :
    u = a.iso.hom := by
  ext U b
  apply InternalHom.ext
  intro T h v
  apply Subtype.ext
  funext x
  exact (hu b h v x).trans (a.iso_apply b h v x).symm

theorem independent (a' : Duality P Q pair) : a.iso = a'.iso :=
  Iso.ext (a'.unique (fun b h v x ↦ a.iso_apply b h v x))

end Duality

end ANNS.ChapterII.Ringed.GeometricDescent
