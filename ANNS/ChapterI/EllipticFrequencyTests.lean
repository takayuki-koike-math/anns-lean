module

public import ANNS.ChapterI.EllipticSymbolPreimage

/-! # Chart tests obtained by Fourier inversion

For a compact smooth frequency datum, realize all physical derivatives as L² vectors and identify their exact Fourier multipliers.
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

def physical (g : FrequencyTest n) (x : Chart n) : ℂ :=
  𝓕⁻ (compactSchwartz g) ((flatten n).symm x)

theorem physical_smooth (g : FrequencyTest n) : ContDiff ℝ ∞ (physical g) :=
  ((𝓕⁻ (compactSchwartz g)).smooth ⊤).comp (flatten n).symm.contDiff

def physicalDerivative (w : List (Fin n)) (g : FrequencyTest n) :=
  schwartzWord (w.map (directions n)) (𝓕⁻ (compactSchwartz g))

theorem diff_physical (w : List (Fin n)) (g : FrequencyTest n) :
    diff w (physical g) = (physicalDerivative w g : Euclidean n → ℂ) ∘ (flatten n).symm := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [diff_cons,ih]
    funext x
    rw [(((physicalDerivative w g).differentiable _).hasFDerivAt.comp x
      (flatten n).symm.hasFDerivAt).fderiv]
    rfl

def physicalJet (w : List (Fin n)) (g : FrequencyTest n) : L2Chart n :=
  Lp.compMeasurePreserving (WithLp.toLp 2) (PiLp.volume_preserving_toLp (Fin n))
    ((physicalDerivative w g).toLp 2 volume)

theorem physicalJet_ae (w : List (Fin n)) (g : FrequencyTest n) :
    physicalJet w g =ᵐ[volume] diff w (physical g) := by
  rw [diff_physical]
  let h := PiLp.volume_preserving_toLp (Fin n)
  exact (Lp.coeFn_compMeasurePreserving _ h).trans
    (h.quasiMeasurePreserving.ae_eq_comp ((physicalDerivative w g).coeFn_toLp 2 volume))

theorem physicalJet_transform (w : List (Fin n)) (g : FrequencyTest n) :
    chartFourier n (physicalJet w g) =ᵐ[volume] fun y ↦ derivativeWord w y * g.val.val y := by
  let v := physicalDerivative w g
  have he : chartFourier n (physicalJet w g) = (𝓕 v).toLp 2 volume := by
    rw [← SchwartzMap.toLp_fourier_eq]
    change 𝓕 (Lp.compMeasurePreserving WithLp.ofLp (PiLp.volume_preserving_ofLp (Fin n))
      (physicalJet w g)) = _
    congr 1
  rw [he]
  refine ((𝓕 v).coeFn_toLp 2 volume).trans (Eventually.of_forall fun y ↦ ?_)
  unfold v physicalDerivative
  rw [word_fourier,FourierTransform.fourier_fourierInv_eq]
  have hc (i : Fin n) : inner ℝ y (directions n i) = y i := by
    rw [real_inner_comm,direction_inner]
  simp only [hc]
  rfl

theorem physicalJet_index (α : MultiIndex n m) (g : FrequencyTest n) :
    chartFourier n (physicalJet (canonicalWord α) g) =ᵐ[volume] fun y ↦
      angularUnit ^ m * monomial α (realCovector (flatten n y)) * g.val.val y := by
  refine (physicalJet_transform _ g).trans (Eventually.of_forall fun y ↦ ?_)
  apply congrArg (· * g.val.val y)
  rw [← monomial_homogeneous]
  exact (OscillatoryJet.canonical_product α (angularUnit • realCovector (flatten n y)))

end ANNS.EllipticLocal
