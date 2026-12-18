module

public import ANNS.ChapterIII.OkaSpaceAtlas
public import Oka.Thickening

/-! # ANNS III.2.52. Viewing the reduced functions and the quotient on the original topological space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace ThickModel

open Reduction Oka Oka.Stein

abbrev reducedSheaf (R : LocRingSpC) : RingSheaf R.space :=
  (TopCat.Sheaf.pushforward RingCat (nil R).j).obj (structureSheaf (object R))

def projection (R : LocRingSpC) : structureSheaf R ⟶ reducedSheaf R where
  hom := CategoryTheory.Functor.whiskerRight (nil R).restrictHom _

def point (x : U) : (nil R).pre U := ⟨(topology R).symm x.val,x.property⟩

theorem point_continuous (U : Opens R.space) :
    Continuous (point (R := R) (U := U)) :=
  ((topology R).symm.continuous.comp continuous_subtypeVal).subtype_mk _

abbrev functions (h : IsComplexSpace R) : Oka.Stein.Functions R.space where
  R := reducedSheaf R
  ev p := (object R).value (U := (nil R).pre _) (point (R := R) p)
  res i p s := value_res (R := object R) ((Opens.map (nil R).j).monotone i) s (point (R := R) p)
  ext := by
    intro V s t e
    refine ReducedFunctions.ext (R := object R) (complex h) (reduced R) (s := s) (t := t)
      (U := (nil R).pre V) fun p ↦ e ⟨p.val.val,p.property⟩
  cont := by
    intro V s
    exact (ReducedFunctions.continuous_value (R := object R) (complex h) (U := (nil R).pre V) s).comp
      (point_continuous V)

theorem map_eq (h : IsComplexSpace R) (s : Sections R.space U) :
    Oka.Stein.ringPart (A := functions h) (R := structureSheaf R) (projection R) U s = (nil R).restriction U s := rfl

theorem value_eq (p : U) (s : Sections R.space U) (h : IsComplexSpace R) :
    (functions h).ev p (Oka.Stein.ringPart (A := functions h) (R := structureSheaf R) (projection R) U s) = R.value p s :=
  (nil R).value_restrict (point (R := R) p) s

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
