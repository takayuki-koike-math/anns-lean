module

public import ANNS.ChapterIII.CoherentCechSpaces

/-! # III.2.173. Continuous complex-linear coboundaries and refinement maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SectionTopology.Cech

open Oka.Grauert Oka.Transfer
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open Set
open scoped ANNS.ChapterIII.SectionTopology
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {ι κ : Type} {U : ι → Opens X} {V : κ → Opens X}
variable [Models M]
open ANNS.CompactCohomology ANNS.TopologicalCohomology

variable (M) (U)

/-- The underlying additive map is literally the one of II.3.79. -/
def outgoing (q : ℕ) : Cochains M U q →L[ℂ] Cochains M U (q+1) where
  toFun := coboundary (ab M).obj U q
  map_add' := map_add (coboundary (ab M).obj U q)
  map_smul' z x := by
    funext t
    rw [coboundary_apply]
    change (∑ i : Fin (q+2), (-1 : ℤ)^i.val •
      rst M (meet_le (X := TopCat.of X) U i.succAbove t) (z • x (t ∘ i.succAbove))) =
      z • (show Sec M (patch U t) from coboundary (ab M).obj U q x t)
    rw [coboundary_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let j := meet_le (X := TopCat.of X) U i.succAbove t
    exact (congrArg ((-1 : ℤ)^i.val • ·)
      (map_smul (SectionTopology.res M j) z (x (t ∘ i.succAbove)))).trans
        (smul_comm _ _ _)
  cont := by
    apply continuous_pi (A := fun t : Fin (q+2) → ι ↦ Sec M (patch U t))
    intro t
    change Continuous (fun x : Cochains M U q ↦
      (show Sec M (patch U t) from coboundary (ab M).obj U q x t))
    simp only [coboundary_apply]
    apply continuous_finsetSum
    intro i _
    exact (((structures M).continuous_res
      (meet_le (X := TopCat.of X) U i.succAbove t)).comp
        (continuous_apply (t ∘ i.succAbove))).zsmul _

variable {U}

def restriction (r : Refines U V) (q : ℕ) : Cochains M U q →L[ℂ] Cochains M V q where
  toFun := OrderedCech.pull (ab M).obj r q
  map_add' := map_add (OrderedCech.pull (ab M).obj r q)
  map_smul' z x := funext fun t ↦
    map_smul (SectionTopology.res M (refine_le r t)) z (x (r.index ∘ t))
  cont := continuous_pi (A := fun t : Fin (q+1) → κ ↦ Sec M (patch V t)) fun t ↦
    ((structures M).continuous_res (refine_le r t)).comp (continuous_apply (r.index ∘ t))

theorem square (r : Refines U V) (q : ℕ) :
    (outgoing M V q).comp (restriction M r q) =
      (restriction M r (q+1)).comp (outgoing M U q) :=
  ContinuousLinearMap.ext fun x ↦ Comparison.d_pull (F := ab M) r x

variable (U)

/-- In degree zero the preceding differential is zero, as in the complex indexed by ℕ. -/
def incoming : ∀ q : ℕ, Cochains M U (q-1) →L[ℂ] Cochains M U q
  | 0 => 0
  | n+1 => outgoing M U n

theorem zero_composite (q : ℕ) : (outgoing M U q).comp (incoming M U q) = 0 := by
  cases q with
  | zero => simp only [incoming, ContinuousLinearMap.comp_zero]
  | succ n => exact ContinuousLinearMap.ext fun x ↦ coboundary_sq (ab M).obj U n x

variable {U}

theorem lower_square (r : Refines U V) (q : ℕ) :
    (restriction M r q).comp (incoming M U q) =
      (incoming M V q).comp (restriction M r (q-1)) := by
  cases q with
  | zero => simp only [incoming, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp]
  | succ n => exact (square M r n).symm

end ANNS.ChapterIII.SectionTopology.Cech

