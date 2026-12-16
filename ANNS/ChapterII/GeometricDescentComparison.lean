module

public import ANNS.ChapterII.GeometricDescentCharts

/-! # ANNS II.3.103. A coordinate-preserving isomorphism onto the sheaf of regular sections. -/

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
variable {M : Modules.Mod (space B)} (b : Frames M r)
    {P : Regular B (Fiber b.transition)} (c : Charts b.transition P)

def coord (i : b.I) (h : T ≤ b.U i) : sec M T ≃ₗ[R (space B) T] sec P.sheaf T :=
  ((b.e i).coord h).trans ((c.triv i).coord h).symm

theorem coord_apply (i : b.I) (h : T ≤ b.U i) (a : sec M T) :
    (c.triv i).coord h (coord b c i h a) = (b.e i).coord h a := LinearEquiv.apply_symm_apply _ _

def matching : LocalMap M P.sheaf b.U where
  map i _ h := (coord b c i h).toLinearMap
  natural i _ _ h k a := by
    apply ((c.triv i).coord (k.trans h)).injective
    change (c.triv i).coord (k.trans h) (resM k (coord b c i h a)) =
      (c.triv i).coord (k.trans h) (coord b c i (k.trans h) _)
    rw [← Triv.coords_res _ h k,coord_apply,coord_apply,Triv.coords_res _ h k]
  agree i j _ h k a := by
    apply ((c.triv i).coord h).injective
    change (c.triv i).coord h (coord b c i h a) = (c.triv i).coord h (coord b c j k a)
    rw [coord_apply,← c.coord_change i j h k,coord_apply,b.transition_coord]

def comparison : M ≅ P.sheaf :=
  (matching b c).iso b.cover (fun i _ h ↦ (coord b c i h).bijective)

theorem comparison_coord (i : b.I) (h : T ≤ b.U i) (a : sec M T) :
    (c.triv i).coord h ((comparison b c).hom.val.app (op T) a) = (b.e i).coord h a := by
  have e := (matching b c).formula b.cover a i le_rfl h
  rw [Framing.resM_id,Framing.resM_id] at e
  exact (congrArg ((c.triv i).coord h) e).trans (coord_apply b c i h a)

theorem comparison_read (i : b.I) (h : T ≤ b.U i) (a : sec M T) (x : T) :
    read b.transition i x.val (P.ev ((comparison b c).hom.val.app (op T) a) x) =
      atPoint B x ∘ ((b.e i).coord h a) := by
  rw [← c.coord_value i h,comparison_coord]

end ANNS.ChapterII.Ringed.GeometricDescent
