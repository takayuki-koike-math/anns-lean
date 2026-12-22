module

public import ANNS.ChapterIII.OkaPresentation
public import ANNS.ChapterIII.OkaEuclideanModel
public import ANNS.ChapterIII.ReductionAtlas
public import ANNS.ChapterIII.SpaceCoherence
public import Oka.AnalyticSpaceValues

/-! # Fully retaining an ANNS complex space, its scalar map, and every morphism -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence ThickModel
open Oka Oka.Grauert
open Oka.Transfer (pre pull)
variable {R T S : LocRingSpC}
variable (h : IsComplexSpace R) (k : IsComplexSpace T) (r : Reduced T) (f : R ⟶ T)

theorem presented : AnalyticChart.Presented (thickening h) R.scalar := by
  intro x
  let P := h.patch x
  have a := P.ideal.isComplexSpace (example_2_3_domain P.domain) P.coherent.1
  have l := presentation_at a (euclidean P.domain) (euclidean_reduced P.domain)
    P.ideal.inclusionMap P.center (ClosedEmbedding.surjective P.ideal.presentation P.center)
  rw [← P.atCenter]
  exact Grauert.Ringed.OpenChart.presentedAt (u := ThickModel.lift a h P.i)
    (openChart a h P.i) l (preserves a h P.i)

/-- Model all complex spaces, including nilpotent thickenings. -/
def analytic : AnalyticSpace where
  carrier := R.space
  hausdorff := h.hausdorff
  compact_neighbourhoods := remark_2_30 h
  countable := h.countable
  A := ThickModel.functions h
  atlas := ThickModel.atlas h
  R := structureSheaf R
  T := thickening h
  scalars := R.scalar
  presented := presented h
  coherent := (coherentRing_iff_oka _).mp h.coherent

def holomorphic : analytic h ⟶ analytic k :=
  ⟨f.val.base,ThickModel.reducedMap h k f,ThickModel.lift h k f,preserves h k f⟩

theorem analytic_object : object (analytic h) = R := rfl

theorem holomorphic_map : map (holomorphic h k f) = f := rfl

theorem holomorphic_id : holomorphic h h (𝟙 R) = 𝟙 (analytic h) := by
  refine AnalyticSpace.Hom.section_ext (fun _ ↦ rfl) ?_
  intro V i s
  exact (Transfer.ρ_id _).symm

theorem holomorphic_comp (t : IsComplexSpace S) (g : T ⟶ S) :
    holomorphic h t (f ≫ g) = holomorphic h k f ≫ holomorphic k t g := by
  refine AnalyticSpace.Hom.section_ext (fun _ ↦ rfl) ?_
  intro V i s
  exact (Transfer.ρ_id _).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

