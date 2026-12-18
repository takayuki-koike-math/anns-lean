module

public import ANNS.ChapterIII.ClosedChartArrows

/-! # ANNS III.2.31. The actual isomorphism over the ambient open chart -/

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

namespace ClosedChart

variable {S L : LocRingSpC} (J : DefiningIdeal R) (K : DefiningIdeal S) (i : S ⟶ R)

variable [LocallyRingedSpace.IsOpenImmersion i.val] (h : Matches J K i)

def backward : K.object ⟶ subset J i :=
  letI := OpenLift.incl_open J.object (window J i)
  OpenLift.factor (incl J i) (fromModel J K i h) (model_range J K i h)

theorem backward_comp : backward J K i h ≫ incl J i = fromModel J K i h :=
  let := OpenLift.incl_open J.object (window J i)
  OpenLift.factor_comp (incl J i) _ _

def iso : subset J i ≅ K.object where
  hom := forward J K i h
  inv := backward J K i h
  hom_inv_id := by
    have := incl_mono J i
    rw [← cancel_mono (incl J i),Category.assoc,backward_comp,Category.id_comp,
      ← cancel_mono J.inclusionMap,Category.assoc,fromModel_comp,← Category.assoc,forward_comp,
      ambient_comp]
  inv_hom_id := by
    have := OpenLift.mono i
    rw [← cancel_mono K.inclusionMap,Category.assoc,forward_comp,Category.id_comp,← cancel_mono i,
      Category.assoc,ambient_comp,← Category.assoc,backward_comp,fromModel_comp]

theorem iso_comp : (iso J K i h).hom ≫ K.inclusionMap ≫ i = incl J i ≫ J.inclusionMap := by
  change forward J K i h ≫ _ = _
  rw [← Category.assoc,forward_comp,ambient_comp]

end ClosedChart

end ANNS.ChapterIII.ComplexGeometry
