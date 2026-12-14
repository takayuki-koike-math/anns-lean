module

public import ANNS.ChapterI.EllipticFourierTranslations
public import ANNS.ChapterI.EllipticDifferenceBounds

/-! # Exact Fourier multipliers for differences of arbitrary length

The continuum derivative symbol is obtained as a pointwise limit at each frequency.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped FourierTransform SchwartzMap RealInnerProductSpace
variable {n : ℕ}

def meshSymbol (i : Fin n) (t : ℕ) (y : Euclidean n) :=
  (stepSize t : ℂ)⁻¹ * (Complex.exp ((stepSize t : ℂ) * (angularUnit * (y i : ℂ))) - 1)

theorem meshSymbol_limit (i : Fin n) (y : Euclidean n) :
    Tendsto (fun t ↦ meshSymbol i t y) atTop (𝓝 (angularUnit * (y i : ℂ))) := by
  have h := ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const (angularUnit * (y i : ℂ))).cexp
  have ht : Tendsto stepSize atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨stepSize_zero,Eventually.of_forall stepSize_pos⟩
  simpa [meshSymbol,Function.comp_def,Complex.real_smul] using h.tendsto_slope_zero_right.comp ht

def symbolWord (w : List (Fin n)) (t : ℕ) (y : Euclidean n) :=
  (w.map fun i ↦ meshSymbol i t y).prod

def derivativeWord (w : List (Fin n)) (y : Euclidean n) :=
  (w.map fun i ↦ angularUnit * (y i : ℂ)).prod

theorem symbolWord_limit (w : List (Fin n)) (y : Euclidean n) :
    Tendsto (fun t ↦ symbolWord w t y) atTop (𝓝 (derivativeWord w y)) := by
  induction w with
  | nil => exact tendsto_const_nhds
  | cons i w ih => exact (meshSymbol_limit i y).mul ih

theorem derivativeWord_continuous (w : List (Fin n)) :
    Continuous (derivativeWord w) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    exact (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i))).mul ih

theorem differenceWord_test (w : List (Fin n)) (t : ℕ) (f : Cut n) :
    ∃ g : Cut n, jet (zeroIndex n) g = differenceWord w t (jet (zeroIndex n) f) ∧
      ∀ y,𝓕 (liftTest g) y = symbolWord w t y * 𝓕 (liftTest f) y := by
  induction w with
  | nil => exact ⟨f,rfl,fun y ↦ (one_mul _).symm⟩
  | cons i w ih =>
    obtain ⟨g,hg,he⟩ := ih
    let h := (stepSize t : ℂ)⁻¹ • (translatedCut (stepVector i t) g - g)
    have eq : jet (zeroIndex n) h = differenceWord (i::w) t (jet (zeroIndex n) f) := by
      rw [differenceWord,← hg,differenceLp,← jet_translated]
      simp only [jet,h,map_smul,map_sub]
    refine ⟨h,eq,?_⟩
    have hlin : liftTest h = (stepSize t : ℂ)⁻¹ •
        (liftTest (translatedCut (stepVector i t) g) - liftTest g) := by ext x : 1; rfl
    intro y
    rw [hlin,FourierTransform.fourier_smul,FourierTransform.fourier_sub]
    simp only [smul_apply,smul_eq_mul,sub_apply,fourier_step,he,
      symbolWord,List.map_cons,List.prod_cons,meshSymbol]
    ring

end ANNS.EllipticLocal
