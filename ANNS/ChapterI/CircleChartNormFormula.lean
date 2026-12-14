module

public import ANNS.ChapterI.CircleLocalizedPeriod
public import ANNS.ChapterI.PeriodicMultiplierBounds
public import ANNS.ChapterI.SobolevNormFormula

/-! # The actual circle chart norm is the sum of localized periodic energies

This is an exact equality, using the constructed finite chart cover,
the actual bundle sections, canonical multiindices and Lebesgue measure.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard
open SmoothPartials
local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

theorem integral_circle_partial (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) (a : Fin 1) {m : ℕ} (α : MultiIndex 1 m) :
    (∫ y : Fin 1 → ℝ,‖coordinatePartial (Pi.basisFun ℝ (Fin 1)) α
      ((bundleCover (2*Real.pi)).sobolevCoordinate (bundlePartition (2*Real.pi))
        (smoothFamily (bundleCover (2*Real.pi)) f) i a) y‖^2)=
      ∫ t in 0..2*Real.pi,‖iteratedDeriv m (periodicProduct f i) t‖^2 := by
  have ha : a=0 := Subsingleton.elim _ _
  subst a
  rw [integral_one_coordinate]
  calc
    _ = ∫ t : ℝ,‖iteratedDeriv m (localAngle f i) t‖^2 := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun t ↦ congrArg (fun z : ℂ ↦ ‖z‖^2)
        (one_partial_eq_iteratedDeriv ((bundleCover (2*Real.pi)).sobolevCoordinate_smooth
          (bundlePartition (2*Real.pi)) _ i 0) α t))
    _ = _ := integral_localAngle_deriv f i m

theorem circle_chart_norm_sq (k : ℕ) (f : CircleSobolev.smoothCircle) :
    ‖(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) k
      (smoothFamily (bundleCover (2*Real.pi)) f)‖^2=
        ∑ i : (anglePartition (2*Real.pi)).Index,PeriodicBounds.energy (2*Real.pi) k (periodicProduct f i) := by
  rw [SmoothBundle.CoordinateCover.sobolev_norm_sq]
  simp only [SmoothBundle.CoordinateCover.SobolevJetIndex,Fintype.sum_prod_type,Fintype.sum_sigma,
    Fintype.sum_unique,integral_circle_partial]
  apply Finset.sum_congr rfl
  intro i _
  unfold PeriodicBounds.energy
  exact Fin.sum_univ_eq_sum_range (fun m ↦ ∫ t in 0..2*Real.pi,‖iteratedDeriv m (periodicProduct f i) t‖^2) (k+1)

theorem periodic_energy_fourier_norm (k : ℕ) (f : CircleSobolev.smoothCircle) :
    PeriodicBounds.energy (2*Real.pi) k (fun t : ℝ ↦ f.val (t : AddCircle (2*Real.pi)))=
      (2*Real.pi)*‖CircleSobolev.smoothFourierLM k f‖^2 := by
  have h := CircleSobolev.smoothFourierLM_annsNorm_sq k f
  simpa only [PeriodicBounds.energy,CircleSobolev.annsNorm,mul_pow,Real.sq_sqrt CircleSobolev.circle_period_pos.le] using h.symm

end ANNS.CircleStandard
