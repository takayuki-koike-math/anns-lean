module

public import ANNSUedaBridge.WideSignal

/-! # ANNS III.3.11. Mean height and preservation of the two sides of the real axis. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Signal.im_zero (h : Signal F r M) (v : OnAxis F) (hy : |y| ≤ r) :
    (∫ x in (0:ℝ)..1, (F (x+y*I)).im) = 0 := by
  have b : (coeff F 0).im = 0 :=
    conj_eq_iff_im.mp (by rw [v.coefficients,neg_zero])
  rw [← h.average hy] at b
  rw [intervalIntegral.integral_of_le zero_le_one] at b ⊢
  exact (integral_im ((h.horizontal hy).integrableOn_Icc.mono_set Ioc_subset_Icc_self)).trans b

theorem Wide.nonreal (a : Wide V F θ r) (hy : 0 < y) (l : y ≤ r) (x : ℝ) :
    (F (x+y*I)).im ≠ 0 := by
  intro e
  let z : ℂ := x+y*I
  let v := (↑V⁻¹:CircleDeg1Lift) (F z).re
  have t : F v = F z := by
    rw [a.real]
    dsimp only [v]
    rw [CircleDeg1Lift.units_apply_inv_apply]
    exact conj_eq_iff_re.mp (conj_eq_iff_im.mpr e)
  have hz : z ∈ band r := line_mem (by rwa [abs_of_pos hy] : |y| ≤ r) x
  have u := congrArg Complex.im (a.inj (real_mem a.pos.le v) hz t)
  simp [z] at u
  linarith

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
