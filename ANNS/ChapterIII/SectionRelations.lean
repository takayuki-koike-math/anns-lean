module

public import ANNS.ChapterIII.SectionSource

/-! # III.2.166. Closed relations among ambient coefficients on nonreduced spaces -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1440000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology

open Oka Oka.Grauert Oka.Stein Oka.Transfer Oka.AnalyticSheaf
open Oka.Grauert.AnalyticSpace Oka.Grauert.Cut
open Set Filter
open scoped Topology
variable {X Y Z : AnalyticSpace} {M N : SheafOfModules.{0} X.R}
variable {U V W : Opens X} {I J : Type} [Fintype I] [Fintype J]
open scoped Oka.Grauert.Cut.Charts

namespace Source

variable (C B : Source X U)

/-- A local linear combination with coefficients pulled back from the given model. -/
def combine (s : I → Sec M U) (a : I → C.E) : Sec M U :=
  ∑ i, C.coeff (a i) • s i

theorem combine_res (k : W ≤ U) (s : I → Sec M U) (a : I → C.E) :
    rst M k (C.combine s a) = (C.restrict k).combine (fun i ↦ rst M k (s i)) a := by
  simp only [combine,rst_sum,rst_smul,coeff_restrict]

theorem combine_map (v : M ⟶ N) (s : I → Sec M U) (a : I → C.E) :
    action v U (C.combine s a) = C.combine (fun i ↦ action v U (s i)) a := by
  simp only [combine,map_sum,map_smul]

abbrev direct := push C.arrow.lift.σ (Open.restrict U M)

abbrev onModel (s : Sec M U) : Sec (C.direct (M := M)) C.D :=
  rst M (Open.up_le U) s

theorem fromModel (s : Sec M U) :
    rst M C.domain (C.onModel s) = s :=
  (rst_rst M C.domain (Open.up_le U) s).trans (rst_id M _)

theorem relation (s : I → Sec M U) (a : I → C.E) :
    lin (fun i ↦ C.onModel (s i)) le_rfl a = 0 ↔ C.combine s a = 0 := by
  let L := Open.up U (pre C.arrow.base C.D)
  let h : L ≤ U := Open.up_le U
  let w : Sec M L := lin (M := C.direct (M := M)) (fun i ↦ C.onModel (s i)) le_rfl a
  have e : rst M C.domain w = C.combine s a := by
    dsimp only [w,lin]
    simp only [rst_id]
    change rst M C.domain (∑ i, pull C.arrow.lift.σ C.D (a i) • rst M h (s i)) = _
    rw [rst_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (rst_smul M C.domain _ _).trans (congrArg₂ (· • ·)
      (C.read_arrow (a i)) (C.fromModel (s i)))
  change w = 0 ↔ _
  rw [← e]
  constructor
  · intro t
    rw [t,rst_zero]
  · intro t
    exact (rst_id M w).symm.trans ((rst_rst M h C.domain w).symm.trans
      ((congrArg (rst M h) t).trans (rst_zero M h)))

/-- No reducedness of X is needed. The module in the reduced ambient space is a direct image. -/
theorem closed_zero (s : I → Sec M U) :
    IsClosed {a : I → C.E | C.combine s a = 0} := by
  have e := Charts.closed_rows (M := C.direct (M := M)) C.P.atlas
    (fun i ↦ C.onModel (s i))
  exact (show {a : I → C.E | C.combine s a = 0} =
    {a : I → C.E | lin (fun i ↦ C.onModel (s i)) le_rfl a = 0} from
      Set.ext fun a => (C.relation s a).symm) ▸ e

end Source

end ANNS.ChapterIII.SectionTopology

