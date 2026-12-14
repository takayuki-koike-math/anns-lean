module

public import ANNS.ChapterI.TorusComplexDerivatives
public import ANNS.ChapterI.GeneralPeriodicMollifiers

/-! # I.8.38(iii): energy for the same periodic convolutions as (i)-(ii)

No new regularization or energy hypothesis is introduced. The classical
d-bar of the actual periodic convolution is identified with convolution of
the given weak derivative, and the factor-four identity follows in Haar L2.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.ComplexTorus
open TorusSmooth TorusWirtinger
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def smoothPeriodize {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n)) :
    space (2*n) :=
  ⟨periodize hc hs u,TorusL2.convolution_lift_smooth
    (realKernel_smooth hc) (realKernel_compact hs) (Lp.memLp u)⟩

theorem complexCover_injective (n : ℕ) :
    Injective (complexCover : space (2*n) → WeakWirtinger.Space n → ℂ) := by
  intro f g h
  apply cover_injective
  funext x
  have he := congrFun h ((coordinates n).symm x)
  change cover f (coordinates n ((coordinates n).symm x))=
    cover g (coordinates n ((coordinates n).symm x)) at he
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using he

theorem smoothPeriodize_dbar {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u g : TorusL2.Space (2*n))
    (j : Fin n) (hw : LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (g : _ → ℂ)) j) :
    TorusWirtinger.dbar j (smoothPeriodize hc hs u)=smoothPeriodize hc hs g := by
  apply complexCover_injective n
  rw [complexCover_dbar]
  exact periodize_dbar hc hs u g j hw

theorem periodize_energy {n : ℕ} {θ : WeakWirtinger.Space n → ℝ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (u : TorusL2.Space (2*n))
    (g : Fin n → TorusL2.Space (2*n))
    (hw : ∀ j,LocalWeakWirtinger.HasDbarOn univ (lift (u : _ → ℂ)) (lift (g j : _ → ℂ)) j) :
    inner ℂ (toL2 (2*n) (negativeLaplacian (smoothPeriodize hc hs u)))
      (ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize hc hs u))=
      (4 : ℂ)*∑ j : Fin n,
        ((‖ContinuousMap.toLp 2 (TorusL2.haar (2*n)) ℂ (periodize hc hs (g j))‖^2 : ℝ) : ℂ) := by
  have he := energy_norm (smoothPeriodize hc hs u)
  simp only [smoothPeriodize_dbar hc hs u _ _ (hw _)] at he
  exact he

end ANNS.ComplexTorus
