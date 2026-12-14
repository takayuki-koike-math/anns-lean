module

public import ANNS.ChapterI.EllipticDifferenceL2

/-! # Fourier translation law in a real coordinate chart

The phase uses the positive sign for the forward translate x ↦ f(v + x).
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


def translatedCut (v : Chart n) (f : Cut n) : Cut n :=
  ⟨SmoothFields.ofContDiff _ _ (fun x ↦ f.val.val (v+x))
    ((smooth _ _ f.val).comp (contDiff_const.add contDiff_id)),
    f.property.comp_homeomorph (Homeomorph.addLeft v)⟩

theorem jet_translated (v : Chart n) (f : Cut n) :
    jet (zeroIndex n) (translatedCut v f) = shift volume (-v) (jet (zeroIndex n) f) := by
  apply Lp.ext
  filter_upwards [jet_value (translatedCut v f),shift_ae volume (-v) (jet (zeroIndex n) f),
    (measurePreserving_add_left volume v).quasiMeasurePreserving.ae_eq_comp (jet_value f)]
    with x hx hy hz
  rw [hy,neg_neg]
  exact hx.trans hz.symm

theorem fourier_value (f : Cut n) :
    chartFourier n (jet (zeroIndex n) f) =ᵐ[volume] fun y ↦ 𝓕 (liftTest f) y := by
  have h := chartFourier_jet_ae (zeroIndex n) f
  simpa [monomial,zeroIndex] using h

theorem fourier_translate (f : Euclidean n → ℂ) (v y : Euclidean n) :
    𝓕 (fun x ↦ f (v+x)) y =
    Complex.exp (angularUnit * (inner ℝ v y : ℂ)) * 𝓕 f y := by
  rw [Real.fourier_eq',Real.fourier_eq',← integral_const_mul]
  conv_rhs => rw [← integral_add_left_eq_self _ v]
  apply integral_congr_ae
  filter_upwards with x
  simp only [inner_add_left,smul_eq_mul,← mul_assoc,← Complex.exp_add,angularUnit]
  push_cast
  ring_nf

theorem direction_inner (i : Fin n) (y : Euclidean n) :
    inner ℝ (directions n i) y = y i := by
  rw [PiLp.inner_apply]
  change (∑ j,inner ℝ ((Pi.basisFun ℝ (Fin n) i) j) (y j)) = _
  simp [Pi.basisFun_apply,Pi.single_apply]

theorem fourier_step (i : Fin n) (t : ℕ) (f : Cut n) (y : Euclidean n) :
    𝓕 (liftTest (translatedCut (stepVector i t) f)) y =
    Complex.exp ((stepSize t : ℂ) * (angularUnit * (y i : ℂ))) * 𝓕 (liftTest f) y := by
  have he : (liftTest (translatedCut (stepVector i t) f) : Euclidean n → ℂ) =
      fun x ↦ liftTest f (stepSize t • directions n i + x) := by
    funext x
    change f.val.val (stepVector i t + flatten n x) =
      f.val.val (flatten n (stepSize t • directions n i + x))
    rw [map_add (flatten n),map_smul (flatten n),directions,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [SchwartzMap.fourier_coe,he,fourier_translate,SchwartzMap.fourier_coe,
    real_inner_smul_left,direction_inner,Complex.ofReal_mul]
  ring_nf

end ANNS.EllipticLocal
