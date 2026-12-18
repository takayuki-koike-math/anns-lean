module

public import ANNS.ChapterIII.ContinuousSectionValues
public import Oka.AnalyticAtlas

/-! # ANNS III.2.45. The actual structure sheaf of a reduced ANNS space as Oka functions -/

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

namespace ReducedFunctions

open Oka Oka.Stein

abbrev functions (h : IsComplexSpace R) (hr : Reduced R) : Oka.Stein.Functions R.space where
  R := structureSheaf R
  ev x := R.value x
  res i x s := value_res (R := R) i s x
  ext h' := ext h hr h'
  cont s := continuous_value h s

variable (h : IsComplexSpace R) (hr : Reduced R)

theorem analytic_iff :
    AnalyticGeometry.AnalyticSubset R A ↔ Oka.Stein.AnalyticSubset (functions h hr) A := Iff.rfl

theorem reduced_open (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] (hr : Reduced R) :
    Reduced T := by
  intro p
  have := hr (i.val.base p)
  exact isReduced_of_injective (openStalk i p).symm
    (openStalk i p).symm.injective

end ReducedFunctions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
