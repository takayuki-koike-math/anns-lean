module

public import ANNS.ChapterII.GeometricPicEdges

/-! # ANNS II.3.104. Sections of the original line space, in the original trivializations. -/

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

namespace Chart
abbrev patch (c : Presentation S ℂˣ ℂ) := opens c.atlas.cocycle
def OverBase (c : Presentation S ℂˣ ℂ) (s : U → c.Total) : Prop :=
  ∀ x, c.projection (s x) = x.val

def coord (c : Presentation S ℂˣ ℂ) (s : U → c.Total) (i : c.Index)
    (x : ↥(U ⊓ patch c i)) : ℂ :=
  (c.atlas.trivialization i (s ⟨x.val,x.property.1⟩)).2

def Regular (B : Functions S) (c : Presentation S ℂˣ ℂ) (U : Opens S) :=
  {s : U → c.Total // OverBase c s ∧ ∀ i, coord c s i ∈ B.ring (U ⊓ patch c i)}

variable {s : U → c.Total}

theorem restore (h : OverBase c s) (i : c.Index) (x : ↥(U ⊓ patch c i)) :
    c.atlas.chartLift i (⟨x.val,x.property.2⟩,coord c s i x) = s ⟨x.val,x.property.1⟩ := by
  let y : U := ⟨x.val,x.property.1⟩
  let e := c.atlas.trivialization i
  have hy : s y ∈ e.source := e.mem_source.mpr ((h y).symm ▸ x.property.2)
  have he : (x.val,coord c s i x) = e (s y) :=
    Prod.ext ((h y).symm.trans (e.coe_fst hy).symm) rfl
  change e.toOpenPartialHomeomorph.symm (x.val,coord c s i x) = s y
  rw [he]
  exact e.toPartialEquiv.left_inv hy

theorem coord_change (h : OverBase c s) (i j : c.Index) (x : U)
    (hi : x.val ∈ patch c i) (hj : x.val ∈ patch c j) :
    coord c s i ⟨x.val,x.property,hi⟩ =
      (c.atlas.transition i j x.val).val * coord c s j ⟨x.val,x.property,hj⟩ := by
  let y : ↥(U ⊓ patch c j) := ⟨x.val,x.property,hj⟩
  change (c.atlas.trivialization i (s x)).2 = _
  have hr : c.atlas.chartLift j (⟨x.val,hj⟩,coord c s j y) = s x := restore h j y
  rw [← hr]
  exact congrArg Prod.snd (c.atlas.transition_formula i j x.val hi hj _)

theorem coord_ext {s t : U → c.Total} (hs : OverBase c s) (ht : OverBase c t)
    (he : ∀ i, coord c s i = coord c t i) : s = t := by
  funext x
  obtain ⟨i,hi⟩ := c.atlas.cover x.val
  let y : ↥(U ⊓ patch c i) := ⟨x.val,x.property,hi⟩
  exact (restore hs i y).symm.trans ((congrArg
    (fun z ↦ c.atlas.chartLift i (⟨x.val,hi⟩,z)) (congrFun (he i) y)).trans (restore ht i y))

end Chart

end ANNS.ChapterII.Ringed.GeometricPic
