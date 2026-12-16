module

public import ANNS.ChapterII.GeometricPicTuples

/-! # ANNS II.3.104. Continuity of a section is equivalent to continuity of its coordinates. -/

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
variable {s : U → c.Total}

theorem continuous_coord (h : OverBase c s) (hs : Continuous s) (i : c.Index) :
    Continuous (coord c s i) := by
  let j : ↥(U ⊓ patch c i) → U := fun x ↦ ⟨x.val,x.property.1⟩
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  let e := c.atlas.trivialization i
  have hm : ∀ x, (s ∘ j) x ∈ e.source :=
    fun x ↦ e.mem_source.mpr ((h (j x)).symm ▸ x.property.2)
  have he : ContinuousOn (fun z ↦ e z) e.source := e.toOpenPartialHomeomorph.continuousOn
  have H : Continuous ((fun z ↦ e z) ∘ (s ∘ j)) := he.comp_continuous (hs.comp hj) hm
  exact H.snd

theorem continuous_of_coord (h : OverBase c s) (hs : ∀ i, Continuous (coord c s i)) :
    Continuous s := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨i,hi⟩ := c.atlas.cover x.val
  let D : Set U := Subtype.val ⁻¹' (patch c i : Set S)
  have ho : IsOpen D := (patch c i).isOpen.preimage continuous_subtypeVal
  apply ContinuousOn.continuousAt (s := D) _ (ho.mem_nhds hi)
  rw [continuousOn_iff_continuous_domRestrict]
  let j : D → ↥(U ⊓ patch c i) := fun y ↦ ⟨y.val.val,y.val.property,y.property⟩
  let k : D → ↥(patch c i) := fun y ↦ ⟨y.val.val,y.property⟩
  have hj : Continuous j := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hk : Continuous k := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have he : D.domRestrict s =
      c.atlas.chartLift i ∘ (fun y ↦ (k y,coord c s i (j y))) :=
    funext fun y ↦ (restore h i (j y)).symm
  rw [he]
  exact (c.atlas.continuous_chartLift i).comp (hk.prodMk ((hs i).comp hj))

theorem continuous_iff (h : OverBase c s) :
    Continuous s ↔ ∀ i, Continuous (coord c s i) :=
  ⟨continuous_coord h,continuous_of_coord h⟩

theorem continuous (s : Regular B c U) : Continuous s.val :=
  continuous_of_coord s.property.1 fun i ↦
    GeometricDescent.continuous_value (B := B) ⟨_,s.property.2 i⟩

theorem section_restrict (p : Edges B c) (k : V ≤ U) (w : sec p.atlas.moduleSheaf U) :
    (sectionEquiv p V (resM k w)).val = (sectionEquiv p U w).val ∘ (homOfLE k) := rfl

end Chart

end ANNS.ChapterII.Ringed.GeometricPic
