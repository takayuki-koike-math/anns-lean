module

public import ANNS.ChapterI.GreeneDivergence
public import ANNS.ChapterI.EllipticVolumeSupport
public import ANNS.ChapterI.EllipticChartIntegral

/-! # Smooth inverse matrix entries without a choice of matrix norm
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

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

variable {A : Chart n → Matrix (Fin n) (Fin n) ℝ}

theorem det_smooth (hA : ∀ i j,ContDiffOn ℝ ∞ (fun y ↦ A y i j) U) :
    ContDiffOn ℝ ∞ (fun y ↦ (A y).det) U := by
  simp only [Matrix.det_apply']
  apply ContDiffOn.sum
  intro σ _
  apply contDiffOn_const.mul
  suffices hp : ∀ s : Finset (Fin n),ContDiffOn ℝ ∞
      (fun y ↦ ∏ i ∈ s,A y (σ i) i) U from hp _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiffOn_const
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hA _ _).mul ih

theorem inv_smooth (hA : ∀ i j,ContDiffOn ℝ ∞ (fun y ↦ A y i j) U)
    (hp : ∀ y ∈ U,(A y).PosDef) (i j : Fin n) :
    ContDiffOn ℝ ∞ (fun y ↦ (A y)⁻¹ i j) U := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  apply ((det_smooth hA).inv (fun y hy ↦ (hp y hy).det_pos.ne')).mul
  apply det_smooth (A := fun y ↦ (A y).updateRow j (Pi.single i 1))
  intro a b
  by_cases ha : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  · simp only [Matrix.updateRow_ne ha]
    exact hA a b

end ANNS.GreeneWu
