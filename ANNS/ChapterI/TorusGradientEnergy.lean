module

public import ANNS.ChapterI.PeriodicConvolutionEnergy
public import ANNS.ChapterI.HilbertBasics

/-! # Actual torus gradient energy and the factor-four d-bar norm

The real coordinate gradient, complex d-bar and negative Laplacian all
refer to the same smooth function and the same normalized Haar L2 class.
The result also applies to the periodized weak data of I.8.38(i)-(ii).
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.TorusWirtinger
open TorusSmooth
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem energy_gradient_inner {n : ℕ} (f : space (2*n)) :
    inner ℂ (toL2 (2*n) (negativeLaplacian f)) (toL2 (2*n) f)=
      ∑ j : Fin n,(inner ℂ (toL2 (2*n) (derivative (realVector j) f))
        (toL2 (2*n) (derivative (realVector j) f))+
      inner ℂ (toL2 (2*n) (derivative (imagVector j) f))
        (toL2 (2*n) (derivative (imagVector j) f))) := by
  simp only [negativeLaplacian,map_neg,map_sum,map_add,inner_neg_left,sum_inner,
    inner_add_left]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [neg_add]
  have hr := derivative_energy (realVector j) f
  have hi := derivative_energy (imagVector j) f
  simp only [map_neg,inner_neg_left] at hr hi
  rw [hr,hi]

theorem gradient_norm_eq_four_dbar {n : ℕ} (f : space (2*n)) :
    (∑ j : Fin n,(‖toL2 (2*n) (derivative (realVector j) f)‖^2+
      ‖toL2 (2*n) (derivative (imagVector j) f)‖^2))=
        4*∑ j : Fin n,‖toL2 (2*n) (dbar j f)‖^2 := by
  have h := (energy_gradient_inner f).symm.trans (energy_norm f)
  have hr := congrArg Complex.re h
  simpa [inner_self_eq_norm_sq_to_K,← Complex.ofReal_pow] using hr

theorem energy_anns {n : ℕ} (f : space (2*n)) :
    Hilbert.innerANNS (toL2 (2*n) (negativeLaplacian f)) (toL2 (2*n) f)=
      (4 : ℂ)*∑ j : Fin n,((‖toL2 (2*n) (dbar j f)‖^2 : ℝ) : ℂ) := by
  change inner ℂ (toL2 (2*n) f) (toL2 (2*n) (negativeLaplacian f))=_
  rw [← inner_conj_symm (toL2 (2*n) f) (toL2 (2*n) (negativeLaplacian f)),energy_norm]
  simp
  left
  exact map_ofNat (starRingEnd ℂ) 4

theorem periodize_gradient_energy {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n))
    (g : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ
      (ComplexTorus.lift (u : _ → ℂ)) (ComplexTorus.lift (g j : _ → ℂ)) j) :
    (∑ j : Fin n,(‖toL2 (2*n) (derivative (realVector j) (ComplexTorus.smoothPeriodize hc hs u))‖^2+
      ‖toL2 (2*n) (derivative (imagVector j) (ComplexTorus.smoothPeriodize hc hs u))‖^2))=
        4*∑ j : Fin n,
          ‖ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (ComplexTorus.periodize hc hs (g j))‖^2 := by
  have h := gradient_norm_eq_four_dbar (ComplexTorus.smoothPeriodize hc hs u)
  simp only [ComplexTorus.smoothPeriodize_dbar hc hs u _ _ (hw _)] at h
  exact h

end ANNS.TorusWirtinger
