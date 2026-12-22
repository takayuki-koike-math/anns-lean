module

public import ANNSUedaBridge.WideUpper

/-! # ANNS III.3.11. Extracting the imaginary part through opposite Fourier coefficients. -/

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

theorem Signal.mirror (h : Signal F r M) (hy : |y| ≤ r) (l : ℤ) :
    conj (modeAt F (-l) (y*I)) =
      ∫ x in (0:ℝ)..1, wv (-l) x * conj (F (x+y*I)) := by
  rw [h.line (-l) hy,intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [map_mul,wv_flip,neg_neg])

theorem Signal.difference (h : Signal F r M) (hy : |y| ≤ r) (l : ℤ) :
    modeAt F l (y*I) - conj (modeAt F (-l) (y*I)) =
      ∫ x in (0:ℝ)..1, wv (-l) x * (F (x+y*I) - conj (F (x+y*I))) := by
  have j : Continuous (fun x : ℝ => wv (-l) x) :=
    (continuous_iff_continuousAt.mpr (fun z => (wv_hol (-l) z).continuousAt)).comp
      Complex.continuous_ofReal
  have t := h.horizontal hy
  rw [h.line l hy,h.mirror hy]
  simp only [mul_sub]
  exact (intervalIntegral.integral_sub ((j.mul t).intervalIntegrable _ _)
    ((j.mul (Complex.continuous_conj.comp t)).intervalIntegrable _ _)).symm

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
