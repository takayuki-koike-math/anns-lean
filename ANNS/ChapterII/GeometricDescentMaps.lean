module

public import ANNS.ChapterII.GeometricDescentSections
public import ANNS.ChapterII.BundleSheafHom

/-! # ANNS II.3.103. Fiberwise maps in the frames of arbitrary finite rank sheaves. -/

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

open CousinData.Vector (Model)
variable {M N : Modules.Mod (space B)} (b : Frames M r) (d : Frames N s)
    {P : Regular B (Fiber b.transition)} (c : Charts b.transition P)
    {Q : Regular B (Fiber d.transition)} (e : Charts d.transition Q)

def transfer : (M ⟶ N) ≃ (P.sheaf ⟶ Q.sheaf) where
  toFun u := (comparison b c).inv ≫ u ≫ (comparison d e).hom
  invFun v := (comparison b c).hom ≫ v ≫ (comparison d e).inv
  left_inv u := by simp
  right_inv v := by simp

theorem transfer_apply (u : M ⟶ N) (a : sec M T) :
    (transfer b d c e u).val.app (op T) ((comparison b c).hom.val.app (op T) a) =
      (comparison d e).hom.val.app (op T) (u.val.app (op T) a) := by
  have he : (comparison b c).hom ≫ transfer b d c e u = u ≫ (comparison d e).hom := by
    change _ ≫ (comparison b c).inv ≫ u ≫ (comparison d e).hom = _
    simp
  exact congrArg (fun f : M ⟶ Q.sheaf ↦ f.val.app (op T) a) he

theorem can_represent (i : b.I) (h : T ≤ b.U i) (x : T) (v : Fiber b.transition x.val) :
    ∃ a : sec M T, P.ev ((comparison b c).hom.val.app (op T) a) x = v := by
  let f := c.e i
  let z := f.constantSection h (f.read x.val v)
  obtain ⟨a,ha⟩ := (localIso (comparison b c) T).surjective z
  exact ⟨a,(congrArg (fun w ↦ P.ev w x) ha).trans (f.left x.val (h x.property) v)⟩

def fiberMatrix (u : M ⟶ N) (p : b.I × d.I) (x : b.common d p) : Matrix (Fin s) (Fin r) ℂ :=
  ((b.matrices d u).localMatrix p).map (atPoint B x)

theorem fiberMatrix_apply (u : M ⟶ N) (p : b.I × d.I) (x : b.common d p)
    (a : sec M (b.common d p)) :
    fiberMatrix b d u p x *ᵥ (atPoint B x ∘ ((b.e p.1).coord inf_le_left a)) =
      atPoint B x ∘ ((d.e p.2).coord inf_le_right (u.val.app _ a)) := by
  refine (funext (fun l ↦ (atPoint B x).map_mulVec ((b.matrices d u).localMatrix p)
    ((b.e p.1).coord inf_le_left a) l)).symm.trans ?_
  exact congrArg (fun v ↦ atPoint B x ∘ v)
    ((b.e p.1).matrix_coord (d.e p.2) u inf_le_left inf_le_right a)

theorem fiber_formula (u : M ⟶ N) (q : ∀ x, Fiber b.transition x →L[ℂ] Fiber d.transition x)
    (hq : ∀ {T : Opens S} (a : sec P.sheaf T) (x : T),
      Q.ev ((transfer b d c e u).val.app (op T) a) x = q x.val (P.ev a x))
    (p : b.I × d.I) (x : b.common d p) (v : Fiber b.transition x.val) :
    read d.transition p.2 x.val (q x.val v) =
      fiberMatrix b d u p x *ᵥ read b.transition p.1 x.val v := by
  obtain ⟨a,rfl⟩ := can_represent b c p.1 inf_le_left x v
  rw [← hq,transfer_apply,comparison_read d e p.2 inf_le_right,
    comparison_read b c p.1 inf_le_left,fiberMatrix_apply]

end ANNS.ChapterII.Ringed.GeometricDescent
