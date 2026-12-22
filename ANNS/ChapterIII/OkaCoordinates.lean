module

public import ANNS.ChapterIII.OkaModelComparison
public import ANNS.ChapterIII.ComplexOpen
public import Oka.AnalyticSpaceCoordinatesChart

/-! # Finite coordinate spaces and their open parts are ANNS manifolds -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

open Oka.Grauert.Normalize Oka.Grauert.SteinFactor

theorem coordinates (I : Type) [Fintype I] :
    IsComplexManifold (object (Coordinates.space I)) := by
  let X := Coordinates.space I
  let e := (Module.finBasis ℂ (I → ℂ)).equivFun.toContinuousLinearEquiv
  let u : X → Fin (Module.finrank ℂ (I → ℂ)) → ℂ := e ∘ Subtype.val
  have p : Stein.Presentation X.A u := presentation_linear (SteinFactor.euclidean I) e
  have k : IsOpenMap u := e.toHomeomorph.isOpenMap.comp isOpen_univ.isOpenMap_subtypeVal
  have d : IsIso (redMap X) := by
    rw [show redMap X = 𝟙 X from reduced_ext fun _ ↦ rfl]
    infer_instance
  refine ⟨X.hausdorff,X.countable,?_⟩
  exact (example_2_3_domain _).chart.ofIso (toDomain (X := X) u p k).symm

theorem coordinates_open {I : Type} [Fintype I] (V : Opens (Coordinates.space I)) :
    IsComplexManifold (object (OpenPart.space (X := Coordinates.space I) V)) :=
  example_2_3_open (coordinates I) V

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace
