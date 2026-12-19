module

public import ANNS.ChapterIII.TestInterchange

/-! # ANNS III.2.118. Regularization of an arbitrary distribution and the translated test functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable (T : Current Ω) (χ : Test Ω) {s t r : ℝ} {g : H n → ℝ}

def probe (s : ℝ) (x : H n) : Stage (carrier χ) :=
  mult χ (fun z ↦ (rho s (x-z) : ℂ))
    (Complex.ofRealCLM.contDiff.comp ((rho_smooth s).comp (by fun_prop)))

def translate (hg : ContDiff ℝ ∞ g) (x : H n) : Stage (carrier χ) :=
  mult χ (fun z ↦ (g (z-x) : ℂ)) (Complex.ofRealCLM.contDiff.comp (hg.comp (by fun_prop)))

theorem probe_continuous (s : ℝ) : Continuous (probe χ s) := by
  apply continuous_stage
  exact (χ.contDiff.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp
    ((rho_smooth s).comp (show ContDiff ℝ ∞ (fun p : H n × H n ↦ p.1 - p.2) by fun_prop)))

theorem translate_continuous (hg : ContDiff ℝ ∞ g) : Continuous (translate χ hg) := by
  apply continuous_stage
  exact (χ.contDiff.comp contDiff_snd).mul (Complex.ofRealCLM.contDiff.comp
    (hg.comp (show ContDiff ℝ ∞ (fun p : H n × H n ↦ p.2 - p.1) by fun_prop)))

def regularized (s : ℝ) (x : H n) : ℝ := (pairing T χ (probe χ s x)).re

def shifted (hg : ContDiff ℝ ∞ g) (x : H n) : ℝ := (pairing T χ (translate χ hg x)).re

theorem regularized_continuous (s : ℝ) : Continuous (regularized T χ s) :=
  Complex.continuous_re.comp ((pairing T χ).continuous.comp (probe_continuous χ s))

theorem shifted_continuous (hg : ContDiff ℝ ∞ g) : Continuous (shifted T χ hg) :=
  Complex.continuous_re.comp ((pairing T χ).continuous.comp (translate_continuous χ hg))

def weight (s : ℝ) (x : H n) := rho s (-x)

theorem weight_continuous (s : ℝ) : Continuous (weight (n := n) s) :=
  (rho_smooth s).continuous.comp continuous_neg

theorem weight_compact (hs : 0 < s) : HasCompactSupport (weight (n := n) s) :=
  (rho_compact hs).comp_homeomorph (Homeomorph.neg _)

theorem interchange (hs : 0 < s) (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) :
    (∫ x,g x • pairing T χ (probe χ s x)) =
      ∫ x,weight s x • pairing T χ (translate χ hg x) := by
  have h (z : H n) : (∫ x,(g x • probe χ s x) z) =
      ∫ x,(weight s x • translate χ hg x) z := by
    rw [← integral_sub_left_eq_self _ volume z]
    apply integral_congr_ae
    filter_upwards with x
    change (g (z-x) : ℂ) * (χ z * (rho s ((z-x)-z) : ℂ)) =
      (rho s (-x) : ℂ) * (χ z * (g (z-x) : ℂ))
    rw [sub_right_comm,sub_self,zero_sub]
    ring
  have e := integral_interchange (pairing T χ)
    (hg.continuous.smul (probe_continuous χ s))
    ((weight_continuous s).smul (translate_continuous χ hg))
    hk.smul_right (weight_compact hs).smul_right h
  have m (c : ℝ) (u : Stage (carrier χ)) :
      pairing T χ (c • u) = c • pairing T χ u :=
    map_smul ((pairing T χ).restrictScalars ℝ) c u
  refine Eq.trans ?_ (e.trans ?_)
  · exact integral_congr_ae (Eventually.of_forall fun x ↦ (m (g x) (probe χ s x)).symm)
  exact integral_congr_ae (Eventually.of_forall fun x ↦ m (weight s x) (translate χ hg x))

end Regularization

end ANNS.ChapterIII.LocalDolbeault
