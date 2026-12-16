module

public import ANNS.ChapterII.ThreeArcsLeray
public import ANNS.ChapterII.CechLerayRecovery

/-! # ANNS Exercises II.2 and II.3. The Appendix sum and the annular sign on every finer cover. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.ThreeArcs

open TopologicalComparison Comparison
attribute [local instance] has_ext
variable {G : Type} [AddCommGroup G] {ι κ : Type} {W : ι → Opens X} {R : κ → Opens X}

def refinedPeriod (r : Refinement V W) (hw : iSup W = ⊤) (G : Type) [AddCommGroup G] :
    Hc (GX X G) W 1 ≃+ G :=
  (recoverOne r (finer_leray G) hw).trans (exercise_II_3_sum G)

theorem refinedPeriod_eq (r : Refinement V W) (hw : iSup W = ⊤) (z : Hc (GX X G) W 1) :
    refinedPeriod r hw G z = sheafPeriod G (kappa (GX X G) 1 hw z) := by
  change exercise_II_3_sum G (recover (finer_leray G) hw 1 z) =
    exercise_II_3_sum G ((toSheaf G).symm _)
  apply congrArg (exercise_II_3_sum G)
  apply (toSheaf G).injective
  rw [AddEquiv.apply_symm_apply]
  exact recover_kappa (finer_leray G) hw z

theorem refinedPeriod_sum (r : Refinement V W) (hw : iSup W = ⊤) (a b c : G) :
    refinedPeriod r hw G (onH (GX X G).obj r 1 (cls a b c)) = a + b + c := by
  change exercise_II_3_sum G (recover (finer_leray G) hw 1 _) = _
  rw [recover_apply,exercise_II_3_sum_apply]

theorem refinedPeriod_further (r : Refinement V W) (s : Refinement V R)
    (t : Refinement W R) (hw : iSup W = ⊤) (hr : iSup R = ⊤) (z : Hc (GX X G) W 1) :
    refinedPeriod s hr G (onH (GX X G).obj t 1 z) = refinedPeriod r hw G z := by
  rw [refinedPeriod_eq,refinedPeriod_eq,kappa_refine t hw hr]

theorem refinedPeriod_coordinate (r : Refinement V W) (hw : iSup W = ⊤)
    (z : Hc (GX X ℤ) W 1)
    (hz : kappa (GX X ℤ) 1 hw z = BaseMap.pullConstant innerMap ℤ 1
      (AnnularExponential.delta AnnularExponential.coordinate)) :
    refinedPeriod r hw ℤ z = -1 := by
  rw [refinedPeriod_eq,hz,inner_coordinate,map_neg,period_generator]

end ANNS.ChapterII.OrderedCech.ThreeArcs
