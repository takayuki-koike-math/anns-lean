module

public import ANNS.ChapterIII.OkaRingedMap
public import Oka.AnalyticSpaceReduced
public import Oka.AnalyticSpaceOpenSpace
public import ANNS.ChapterIII.OkaSpaceAtlas

/-! # ANNS III.2.167. Reduced spaces with the given scalar map, and open subspaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1030000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
open Oka Oka.Grauert Oka.Grauert.AnalyticSpace
variable {X Y Z : AnalyticSpace}

variable {R : LocRingSpC} (h : IsComplexSpace R) (r : Reduced R)

/-- Subspace restriction agrees even on the level of structure maps. -/
theorem open_eq (U : Opens X) : object (OpenPart.space U) = (object X).restrict U := rfl

theorem open_inclusion (U : Opens X) :
    map (OpenPart.inclusion U) = LocRingSpC.inclusion (object X) U := rfl

theorem reduced_scalars : (ReducedFunctions.atlas h r).scalars = R.scalar := by
  ext z
  apply (ReducedFunctions.functions h r).ext
  intro x
  refine ((ReducedFunctions.atlas h r).ev_scalars z x).trans ?_
  change z = R.value (U := ⊤) x (R.scalar z)
  simpa [Ringed.constants] using (R.value_const x z).symm

/-- Use the given scalar map to keep the object and its structure sheaf definitionally. -/
def reduced : AnalyticSpace where
  carrier := R.space
  hausdorff := h.hausdorff
  compact_neighbourhoods := remark_2_30 h
  countable := h.countable
  A := ReducedFunctions.functions h r
  atlas := ReducedFunctions.atlas h r
  R := structureSheaf R
  T := unthick (ReducedFunctions.functions h r)
  scalars := R.scalar
  presented := (reduced_scalars h r) ▸ AnalyticChart.presented (ReducedFunctions.atlas h r)
  coherent := by
    let := h.hausdorff
    let := h.countable
    let := remark_2_30 h
    exact (ReducedFunctions.atlas h r).coherent

theorem reduced_eq : object (reduced h r) = R := rfl

/-- The canonical scalar choice in an Oka model agrees with the ANNS one. -/
def fromModel {V : Type} [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
    [SecondCountableTopology V] {B : Oka.Stein.Functions V} (a : Grauert.Atlas B)
    {f : TopCat.of V ⟶ TopCat.of R.space}
    (b : Grauert.Map B (ReducedFunctions.functions h r) f) :
    ofReduced a ⟶ reduced h r :=
  ⟨f,b,liftReduced b, by
    change AnalyticChart.Preserves (liftReduced b) a.scalars R.scalar
    rw [← reduced_scalars h r]
    exact AnalyticChart.reduced a (ReducedFunctions.atlas h r) b⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.OkaSpace



