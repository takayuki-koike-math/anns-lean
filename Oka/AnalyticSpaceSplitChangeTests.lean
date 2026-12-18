module

public import Oka.AnalyticSpaceSplitVerticalTests
public import Oka.AnalyticSpaceSplitChangeMap

/-! Transfer the monomorphism, epimorphism and closed immersion tests to the actual split Stein comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart SplitExtension


namespace Split
variable {W X Y Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable (sq : IsPullback j g f k)
variable {M : SheafOfModules.{0} X.R} (m : Coherent X.R M) (h : SteinProjection f)

variable (l : SteinProjection g)

theorem compareDirect_vertical :
    compareDirect sq m h l = vertical
      (back_coherent (direct_coherent m f h.proper) k)
      (direct_coherent (back_coherent m j) g l.proper) (BaseChange.ordinary sq M) :=
  compareDirect_eq sq m h l

theorem compareDirect_epi :
    Epi (compareDirect sq m h l) ↔ Mono (BaseChange.change sq 0 M) := by
  rw [compareDirect_vertical,vertical_epi,BaseChange.ordinary_mono]

theorem compareDirect_mono :
    Mono (compareDirect sq m h l) ↔ Epi (BaseChange.change sq 0 M) := by
  rw [compareDirect_vertical,vertical_mono,BaseChange.ordinary_epi]

theorem compareDirect_closed :
    ClosedImmersion (compareDirect sq m h l) ↔ Epi (BaseChange.change sq 0 M) := by
  rw [compareDirect_vertical,vertical_closed,BaseChange.ordinary_epi]

theorem compareDirect_iso_of_both [Epi (compareDirect sq m h l)] [Mono (compareDirect sq m h l)] :
    IsIso (compareDirect sq m h l) := by
  apply (compareDirect_iso sq m h l).mpr
  have := (compareDirect_epi sq m h l).mp inferInstance
  have := (compareDirect_mono sq m h l).mp inferInstance
  exact isIso_of_mono_of_epi _
end Split
end Oka.Grauert.AnalyticSpace
