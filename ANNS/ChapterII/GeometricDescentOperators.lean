module

public import ANNS.ChapterII.GeometricDescentOperatorFrame

/-! # ANNS II.3.103. Glue the pointwise evaluation maps for operator sections, including nonconstant ranks. -/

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

open InternalHom (homSheaf atOpen)
variable {V W L : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
    {P : Regular B V} {Q : Regular B W} {Z : Regular B L} {actOn : ∀ x, L x → V x → W x}

structure Operators (P : Regular B V) (Q : Regular B W) (Z : Regular B L)
    (actOn : ∀ x, L x → V x → W x) where
  patch : S → Opens S
  mem : ∀ x, x ∈ patch x
  srcRank : S → ℕ
  dstRank : S → ℕ
  basis : ∀ x, OperatorFrame P Q Z actOn (patch x) (srcRank x) (dstRank x)

namespace Operators
variable (a : Operators P Q Z actOn)

theorem cover : iSup a.patch = ⊤ :=
  top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,a.mem x⟩)

def matching : LocalMap Z.sheaf (homSheaf P.sheaf Q.sheaf) a.patch where
  map i _ h := ((a.basis i).matching h).toLinearMap
  natural i _ _ h k b := (a.basis i).matching_res h k b
  agree i j _ h k b := (a.basis i).agree (a.basis j) h k b

def iso : Z.sheaf ≅ homSheaf P.sheaf Q.sheaf :=
  a.matching.iso a.cover (fun i _ h ↦ ((a.basis i).matching h).bijective)

theorem iso_apply (b : sec Z.sheaf U) (h : T ≤ U) (v : sec P.sheaf T) (x : T) :
    Q.ev (atOpen (a.iso.hom.val.app (op U) b) h v) x =
      actOn x.val (Z.ev b ⟨x.val,h x.property⟩) (P.ev v x) := by
  let K := T ⊓ a.patch x.val
  let k : K ≤ T := inf_le_left
  let l : K ≤ a.patch x.val := inf_le_right
  let y : K := ⟨x.val,x.property,a.mem x.val⟩
  have he : resM (k.trans h) (a.iso.hom.val.app (op U) b) =
      (a.basis x.val).matching l (resM (k.trans h) b) :=
    a.matching.formula a.cover b x.val (k.trans h) l
  change Q.ev (resM k (atOpen (a.iso.hom.val.app (op U) b) h v)) y = _
  rw [InternalHom.natural]
  change Q.ev (atOpen (resM (k.trans h) (a.iso.hom.val.app (op U) b)) le_rfl
    (resM k v)) y = _
  rw [he,(a.basis x.val).matching_apply]
  rfl

theorem unique {u : Z.sheaf ⟶ homSheaf P.sheaf Q.sheaf}
    (hu : ∀ {U T : Opens S} (b : sec Z.sheaf U) (h : T ≤ U) (v : sec P.sheaf T) (x : T),
      Q.ev (atOpen (u.val.app (op U) b) h v) x =
        actOn x.val (Z.ev b ⟨x.val,h x.property⟩) (P.ev v x)) :
    u = a.iso.hom := by
  ext U b
  apply InternalHom.ext
  intro T h v
  apply Q.ext
  intro x
  exact (hu b h v x).trans (a.iso_apply b h v x).symm

theorem independent (a' : Operators P Q Z actOn) : a.iso = a'.iso :=
  Iso.ext (a'.unique (fun b h v x ↦ a.iso_apply b h v x))

end Operators

end ANNS.ChapterII.Ringed.GeometricDescent
