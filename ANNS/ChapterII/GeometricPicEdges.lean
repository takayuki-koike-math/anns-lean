module

public import ANNS.ChapterII.GeometricPicAtlas

/-! # ANNS II.3.104. Recover each scalar transition from the actual gluing data. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

open CousinData (Presentation)
open ContinuousAtlas (opens total)
open Descent.Frame (sec resM resR)
variable {c : Presentation S ℂˣ ℂ}

structure Edges (B : Functions S) (c : Presentation S ℂˣ ℂ) where
  u : A (units (space B)) (opens c.atlas.cocycle) 1
  closed : d (units (space B)) (opens c.atlas.cocycle) 1 u = 0
  entry : ∀ t (x : meet (opens c.atlas.cocycle) t),
    (ev x (u t)).toMul = c.atlas.transition (t 0) (t 1) x.val

namespace Edges
variable (p : Edges B c)

def atlas : Atlas (space B) := ⟨c.Index,opens c.atlas.cocycle,total _,p.u,p.closed⟩

theorem g_apply (i j : c.Index) (h : U ≤ p.atlas.U i) (k : U ≤ p.atlas.U j) (x : U) :
    atPoint B x (p.atlas.g i j h k) = (c.atlas.transition i j x.val).val :=
  congrArg Units.val (p.entry ![i,j] ⟨x.val,by
    intro l; fin_cases l
    · exact h x.property
    · exact k x.property⟩)

end Edges

def Matches.edges (a : Matches B P) (v : A P.sheaf (opens c.atlas.cocycle) 1)
    (hv : d P.sheaf (opens c.atlas.cocycle) 1 v = 0)
    (he : ∀ t (x : meet (opens c.atlas.cocycle) t),
      (v t).val x = Additive.ofMul (c.atlas.transition (t 0) (t 1) x.val)) :
    Edges B c where
  u := (a.toAtlas (total _) v hv).a
  closed := (a.toAtlas (total _) v hv).closed
  entry t x := congrArg (fun y : P.group (meet (opens c.atlas.cocycle) t) ↦ (y.val x).toMul)
    (congrFun (a.recover (total _) v hv) t) |>.trans (congrArg Additive.toMul (he t x))

end ANNS.ChapterII.Ringed.GeometricPic
