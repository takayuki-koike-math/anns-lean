module

public import ANNS.ChapterI.GreeneExteriorExpansion

/-! # Smoothness of the induced form metric in a moving nonorthonormal frame
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open scoped ComplexConjugate
variable {n p : ℕ} {U : Set (Chart n)}

theorem product_smooth {ι : Type*} (s : Finset ι) (g : ι → Chart n → ℝ)
    (h : ∀ i,ContDiffOn ℝ ∞ (g i) U) :
    ContDiffOn ℝ ∞ (fun y ↦ ∏ i ∈ s,g i y) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem cometric_smooth {G : Chart n → Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i j,ContDiffOn ℝ ∞ (fun y ↦ G y i j) U)
    (a b : ScalarAlt n p) : ContDiffOn ℝ ∞ (fun y ↦ cometricPair (G y) a b) U := by
  unfold cometricPair
  apply contDiffOn_const.mul
  apply ContDiffOn.sum
  intro u _
  apply ContDiffOn.sum
  intro v _
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (product_smooth Finset.univ
    (fun i y ↦ G y (u i) (v i)) (fun _ ↦ h _ _))).mul contDiffOn_const

end ANNS.GreeneWu
