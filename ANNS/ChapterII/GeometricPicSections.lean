module

public import ANNS.ChapterII.GeometricPicContinuity
public import ANNS.ChapterII.GeometricPicSmooth
public import ANNS.ChapterII.GeometricPicContinuous

/-! # ANNS II.3.104. The actual section spaces on every open subset and their restriction maps. -/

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
open Chart

namespace Continuous
def gluing (c : Presentation S ℂˣ ℂ) : Edges (Functions.continuous S) c :=
  (continuous_matches S).edges (ContinuousAtlas.edges c.atlas.cocycle) (closed_scalar c)
    (fun _ _ ↦ rfl)

abbrev Sections (c : Presentation S ℂˣ ℂ) (U : Opens S) :=
  {s : U → c.Total // OverBase c s ∧ Continuous s}

def sections (c : Presentation S ℂˣ ℂ) (U : Opens S) :
    sec (atlas c).moduleSheaf U ≃ Sections c U :=
  (sectionEquiv (gluing c) U).trans {
    toFun f := ⟨f.val,f.property.1,Chart.continuous f⟩
    invFun f := ⟨f.val,f.property.1,fun i ↦ (continuous_section _).mpr
      (continuous_coord f.property.1 f.property.2 i)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem restrict (k : V ≤ U) (z : sec (atlas c).moduleSheaf U) :
    (sections c V (resM k z)).val = (sections c U z).val ∘ (homOfLE k) := rfl

theorem coord_sections (z : (atlas c).tuples U) (i : c.Index) :
    coord c (sections c U z).val i = (z.val i).val :=
  coord_lift (gluing c) z i
end Continuous

namespace Smooth
open ContinuousAtlas.Smooth
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [ChartedSpace H S] [IsManifold 𝓘(ℝ,H) ∞ S] {b : Presented H S}

def gluing (b : Presented H S) : Edges (smoothRing H S) b.val :=
  (smooth_matches H S).edges (smoothEdges b.property) (smoothClosed b.property)
    (fun _ _ ↦ rfl)

abbrev Sections (b : Presented H S) (U : Opens S) :=
  {s : U → b.val.Total // OverBase b.val s ∧
    ∀ i, ContMDiff 𝓘(ℝ,H) 𝓘(ℝ,ℂ) ∞ (coord b.val s i)}

def sections (b : Presented H S) (U : Opens S) :
    sec (atlas b).moduleSheaf U ≃ Sections b U :=
  (sectionEquiv (gluing b) U).trans {
    toFun f := ⟨f.val,f.property.1,fun i ↦ (smooth_section _).mp (f.property.2 i)⟩
    invFun f := ⟨f.val,f.property.1,fun i ↦ (smooth_section _).mpr (f.property.2 i)⟩
    left_inv _ := rfl
    right_inv _ := rfl }

theorem restrict (k : V ≤ U) (z : sec (atlas b).moduleSheaf U) :
    (sections b V (resM k z)).val = (sections b U z).val ∘ (homOfLE k) := rfl

theorem coord_sections (z : (atlas b).tuples U) (i : b.val.Index) :
    coord b.val (sections b U z).val i = (z.val i).val :=
  coord_lift (gluing b) z i

theorem continuous (s : Sections b U) : Continuous s.val :=
  continuous_of_coord s.property.1 fun i ↦ (s.property.2 i).continuous
end Smooth

end ANNS.ChapterII.Ringed.GeometricPic
