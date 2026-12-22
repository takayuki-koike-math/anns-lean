module

public import ANNS.ChapterIII.KazamaNeighborhoodLimit

/-! # ANNS III.2.200. The coefficient on germs of genuine sheaf cohomology classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1390000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open ANNS.ChapterII
variable {b : Bool}
attribute [local instance] openModule

variable (b : Bool) (i : Radii)

def discGerm : sheafH A hu (disc b (size i)) 1 →ₗ[ℂ] neighborhoodLimit A hu b :=
  (germ A hu b (tubes A hu i)).comp (openCongr A hu (part_tube A hu b i)).symm.toLinearMap

theorem discGerm_eq (x : sheafH A hu (disc b (size i)) 1) :
    discGerm A hu b i x =
      tubeLeg A hu b i (firstCohomology A hu (circular_disc b (size i)) x) := by
  let e := openCongr A hu (part_tube A hu b i)
  let t := toCoker A hu (circular_disc b (size i))
  have k : tubeModel A hu b i (e.symm x) = t x := congrArg t (e.apply_symm_apply x)
  exact (tubeLeg_model A hu b i (e.symm x)).symm.trans (congrArg (tubeLeg A hu b i) k)

theorem discGerm_rep (g : E1 A (disc b (size i))) :
    discGerm A hu b i (representOne A hu (circular_disc b (size i)) g) =
      tubeLeg A hu b i (proj (stable_disc hu b (size i)) (differenceMean A g)) := by
  rw [discGerm_eq,firstCohomology_apply,differenceMean_eq]

theorem discGerm_seam (f : Space (disc b (size i))) :
    discGerm A hu b i (representOne A hu (circular_disc b (size i))
      (0,embed A.l A.h f)) =
      tubeLeg A hu b i (proj (stable_disc hu b (size i)) f) := by
  let c : Circular (disc b (size i)) := circular_disc b (size i)
  let _ := oneTopology A hu c
  have h : firstCohomology A hu c (representOne A hu c (0,embed A.l A.h f)) = proj (c hu) f :=
    (congrArg (sheafOne A hu c) (sheafOne_seam A hu c f).symm).trans
      ((sheafOne A hu c).apply_symm_apply _)
  exact (discGerm_eq A hu b i _).trans (congrArg (tubeLeg A hu b i) h)

theorem puncture_discGerm (x : sheafH A hu (disc false (size i)) 1) :
    punctureGerms A hu (discGerm A hu false i x) =
      discGerm A hu true i (restriction A hu (delete_zero (size i)) 1 x) := by
  rw [discGerm_eq,discGerm_eq,puncture_tubeLeg]
  exact congrArg (tubeLeg A hu true i) (toCoker_res A hu (circular_disc false (size i))
    (circular_disc true (size i)) (delete_zero (size i)) x).symm

variable (d : Bound u)

theorem coefficient_rep (g : E1 A (disc b (size i))) :
    germCoefficient A hu d b
      (discGerm A hu b i (representOne A hu (circular_disc b (size i)) g)) =
      coefficient (differenceMean A g) := by
  rw [discGerm_rep,germCoefficient_tube]

theorem coefficient_seam (f : Space (disc b (size i))) :
    germCoefficient A hu d b
      (discGerm A hu b i (representOne A hu (circular_disc b (size i))
        (0,embed A.l A.h f))) = coefficient f := by
  rw [discGerm_seam,germCoefficient_tube]

end ANNS.ChapterIII.Kazama.Suspension
