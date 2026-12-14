module

public import ANNS.ChapterI.EllipticFourierWord

/-! # Plancherel transform in the actual coordinate norm

The charts use the sup norm on tuples. Transport to Euclidean space is
measure preserving. The chain rule transports the directions, and the
L² Fourier transform gives an isometry with the exact derivative formula.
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

abbrev Chart (n : ℕ) := Fin n → ℝ
abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev L2Chart (n : ℕ) := Lp ℂ 2 (volume : Measure (Chart n))
abbrev Cut (n : ℕ) := compactSubmodule (Chart n)

variable {n m : ℕ}

def flatten (n : ℕ) : Euclidean n ≃L[ℝ] Chart n :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)

def directions (n : ℕ) (i : Fin n) : Euclidean n :=
  (flatten n).symm (Pi.basisFun ℝ (Fin n) i)

def liftTest (f : Cut n) : 𝓢(Euclidean n,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flatten n) (compactSchwartz f)

def chartFourier (n : ℕ) :
    L2Chart n →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Euclidean n)) :=
  (Lp.fourierTransformₗᵢ (Euclidean n) ℂ).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ ℂ WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin n)))

theorem lift_derivative (w : List (Fin n)) (f : Cut n) :
    (schwartzWord (w.map (directions n)) (liftTest f) : Euclidean n → ℂ) =
    (schwartzWord (w.map (Pi.basisFun ℝ (Fin n))) (compactSchwartz f) : Chart n → ℂ) ∘
      flatten n := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    let g := schwartzWord (w.map (Pi.basisFun ℝ (Fin n))) (compactSchwartz f)
    funext y
    change fderiv ℝ (schwartzWord (w.map (directions n)) (liftTest f)) y (directions n i) =
      fderiv ℝ g (flatten n y) (Pi.basisFun ℝ (Fin n) i)
    rw [ih]
    change fderiv ℝ (g ∘ flatten n) _ _ = _
    rw [((g.differentiable _).hasFDerivAt.comp y (flatten n).hasFDerivAt).fderiv]
    change fderiv ℝ g _ (flatten n ((flatten n).symm _)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]

def jet (α : MultiIndex n m) (f : Cut n) : L2Chart n :=
  partialL2 (Pi.basisFun ℝ (Fin n)) volume α f

theorem chartFourier_jet (α : MultiIndex n m) (f : Cut n) :
    chartFourier n (jet α f) = (𝓕 (fourierJet (directions n) α (liftTest f))).toLp 2 volume := by
  rw [← SchwartzMap.toLp_fourier_eq]
  change 𝓕 (Lp.compMeasurePreserving WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin n)) (jet α f)) = _
  congr 1
  apply Lp.ext
  rw [jet,partialL2_eq_schwartz]
  let g := schwartzWord ((canonicalWord α).map (Pi.basisFun ℝ (Fin n))) (compactSchwartz f)
  have h := PiLp.volume_preserving_ofLp (Fin n)
  filter_upwards [Lp.coeFn_compMeasurePreserving (g.toLp 2 volume) h,
    h.quasiMeasurePreserving.ae_eq_comp (g.coeFn_toLp 2 volume),
    (fourierJet (directions n) α (liftTest f)).coeFn_toLp 2 volume] with x hx hy hz
  exact (hx.trans hy).trans ((congrFun (lift_derivative (canonicalWord α) f) x).symm.trans hz.symm)

theorem chartFourier_jet_ae (α : MultiIndex n m) (f : Cut n) :
    chartFourier n (jet α f) =ᵐ[volume] fun y ↦
      angularUnit ^ m * monomial α (realCovector (frequency (directions n) y)) * 𝓕 (liftTest f) y := by
  rw [chartFourier_jet]
  exact (SchwartzMap.coeFn_toLp _ _ _).trans
    (Eventually.of_forall (fourierJet_apply _ _ _))

end ANNS.EllipticLocal
