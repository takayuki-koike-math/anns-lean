module

public import ANNS.ChapterI.EllipticUnitSphere
public import ANNS.ChapterI.RellichPartialDerivative
public import Mathlib.Analysis.Fourier.LpSpace

/-! # Fourier transform of the native multi-index partial derivatives

Keep the real Fourier covector and the common complex factor (2πi)^m
separate. This lets ellipticity be tested on real, not complex, covectors.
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
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev

open scoped FourierTransform SchwartzMap RealInnerProductSpace
open LineDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n m : ℕ}

def angularUnit : ℂ := 2 * Real.pi * Complex.I

theorem word_fourier (b : Fin n → E) (w : List (Fin n)) (f : 𝓢(E,ℂ)) (y : E) :
    𝓕 (schwartzWord (w.map b) f) y =
      (w.map fun i ↦ angularUnit * (inner ℝ y (b i) : ℂ)).prod * 𝓕 f y := by
  induction w with
  | nil =>
    simp only [List.map_nil,List.prod_nil,one_mul]
    rfl
  | cons i w ih =>
    change 𝓕 (lineDerivOp (b i) (schwartzWord (w.map b) f)) y = _
    have ht : HasTemperateGrowth (fun x : E ↦ inner ℝ x (b i)) := by fun_prop
    rw [SchwartzMap.fourier_lineDerivOp_eq,smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht,ih]
    simp only [List.map_cons,List.prod_cons,Complex.real_smul,smul_eq_mul,angularUnit]
    ring

def fourierJet (b : Fin n → E) (α : MultiIndex n m) (f : 𝓢(E,ℂ)) : 𝓢(E,ℂ) :=
  schwartzWord ((canonicalWord α).map b) f

def frequency (b : Fin n → E) (y : E) : Fin n → ℝ := fun i ↦ inner ℝ y (b i)

theorem fourierJet_apply (b : Fin n → E) (α : MultiIndex n m) (f : 𝓢(E,ℂ)) (y : E) :
    𝓕 (fourierJet b α f) y = angularUnit ^ m *
      monomial α (realCovector (frequency b y)) * 𝓕 f y := by
  rw [fourierJet,word_fourier]
  have h := monomial_homogeneous α (realCovector (frequency b y)) angularUnit
  rw [← h]
  exact congrArg (· * 𝓕 f y)
    (OscillatoryJet.canonical_product α (angularUnit • realCovector (frequency b y)))

end ANNS.EllipticLocal
