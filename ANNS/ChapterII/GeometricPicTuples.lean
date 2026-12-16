module

public import ANNS.ChapterII.GeometricPicCharts

/-! # ANNS II.3.104. Glue the compatible coordinates to a unique section of the line space. -/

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
variable (p : Edges B c)

def read (s : Regular B c U) : p.atlas.tuples U := by
  refine ⟨fun i ↦ ⟨coord c s.val i,s.property.2 i⟩,?_⟩
  intro i j D h hi hj
  apply Subtype.ext
  funext x
  change coord c s.val i ⟨x.val,h x.property,hi x.property⟩ =
    atPoint B x (p.atlas.g i j hi hj) * coord c s.val j ⟨x.val,h x.property,hj x.property⟩
  rw [p.g_apply]
  exact coord_change s.property.1 i j ⟨x.val,h x.property⟩ (hi x.property) (hj x.property)

abbrev value (a : p.atlas.tuples U) (i : c.Index) (x : ↥(U ⊓ patch c i)) : ℂ :=
  atPoint B x (a.val i)

theorem value_change (a : p.atlas.tuples U) (i j : c.Index) (x : U)
    (hi : x.val ∈ patch c i) (hj : x.val ∈ patch c j) :
    value p a i ⟨x.val,x.property,hi⟩ =
      (c.atlas.transition i j x.val).val * value p a j ⟨x.val,x.property,hj⟩ := by
  let D := U ⊓ (patch c i ⊓ patch c j)
  let y : D := ⟨x.val,x.property,hi,hj⟩
  have h := congrArg (atPoint B y) (a.property i j D inf_le_left
    (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))
  rw [map_mul,p.g_apply] at h
  exact h

def lift (a : p.atlas.tuples U) (x : U) : c.Total :=
  let j := (c.atlas.cover x.val).choose
  let hj := (c.atlas.cover x.val).choose_spec
  c.atlas.chartLift j (⟨x.val,hj⟩,value p a j ⟨x.val,x.property,hj⟩)

theorem over_lift (a : p.atlas.tuples U) : OverBase c (lift p a) :=
  fun _ ↦ c.atlas.chartLift_projection _ _

theorem coord_lift (a : p.atlas.tuples U) (i : c.Index) :
    coord c (lift p a) i = value p a i := by
  funext x
  let y : U := ⟨x.val,x.property.1⟩
  let j := (c.atlas.cover x.val).choose
  have hj : x.val ∈ patch c j := (c.atlas.cover x.val).choose_spec
  exact (congrArg Prod.snd (c.atlas.transition_formula i j x.val x.property.2 hj
    (value p a j ⟨x.val,x.property.1,hj⟩))).trans
      (value_change p a i j y x.property.2 hj).symm

def sectionEquiv (U : Opens S) : sec p.atlas.moduleSheaf U ≃ Regular B c U where
  toFun a := ⟨lift p a, over_lift p a, fun i ↦ by rw [coord_lift]; exact (a.val i).property⟩
  invFun := read p
  left_inv a := Subtype.ext (funext fun i ↦ Subtype.ext (coord_lift p a i))
  right_inv s := Subtype.ext (coord_ext (over_lift p _) s.property.1
    (fun i ↦ coord_lift p (read p s) i))

end Chart

end ANNS.ChapterII.Ringed.GeometricPic
