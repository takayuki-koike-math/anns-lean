module

public import Oka.AnalyticSpaceSplitVerticalTests
public import Oka.AnalyticSpaceSplitStein
public import Oka.AnalyticSpaceSteinEpic
public import Oka.AnalyticSpaceSteinImmersion

/-! For split extensions of a Stein projection the structural mono and epi tests reduce separately to tests on the added module map. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {X Y : AnalyticSpace} {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Y.R}
variable (m : Coherent X.R M) (n : Coherent Y.R N) (f : X ⟶ Y)
variable (v : N ⟶ push f.lift.σ M) (h : SteinProjection f)

theorem map_factor (t : IsProperMap f.base) :
    map m n f v = first m f t ≫ vertical n (direct_coherent m f t) v := by
  refine Hom.section_ext (fun _ => rfl) ?_
  intro U i s
  exact (ρ_id _).symm

include h

theorem map_unit_mono :
    Mono (UnitMap.arrow (map m n f v)) ↔ Mono v := by
  rw [map_factor m n f v h.proper]
  exact (SteinChange.unit_mono _ _ (first_stein m f h)).trans
    ((UnitMap.mono_iff_epi _ isProperMap_id).trans (vertical_epi _ _ v))

theorem map_unit_epi :
    Epi (UnitMap.arrow (map m n f v)) ↔ Epi v := by
  rw [map_factor m n f v h.proper]
  exact (SteinChange.unit_epi _ _ (first_stein m f h)).trans
    ((UnitMap.epi_iff_mono _ isProperMap_id Function.injective_id).trans (vertical_mono _ _ v))
end Split
end Oka.Grauert.AnalyticSpace
