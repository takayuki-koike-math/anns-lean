module

public import ANNS.ChapterI.EllipticDistributionChart
public import ANNS.ChapterI.EllipticAbsoluteJacobian
public import ANNS.ChapterI.EllipticGramTransfer

/-! # Transporting scalar tests with the density Jacobian

The inverse chart differential supplies the absolute determinant. This also works on a nonorientable manifold.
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


variable (e : OpenPartialHomeomorph (Chart n) (Chart n)) {f a : Chart n → ℂ}

def moveDensity (a f : Chart n → ℂ) : Chart n → ℂ :=
  e.target.indicator fun y ↦ Complex.ofReal |(fderiv ℝ e.symm y).det| * a (e.symm y) * f (e.symm y)

theorem moveDensity_zero (f : Chart n → ℂ) (a : Chart n → ℂ)
    (y : Chart n) (hy : y ∈ e.target) (hn : y ∉ e '' tsupport f) :
    Complex.ofReal |(fderiv ℝ e.symm y).det| * a (e.symm y) * f (e.symm y) = 0 := by
  have h : e.symm y ∉ tsupport f := fun h ↦ hn ⟨_,h,e.right_inv hy⟩
  rw [image_eq_zero_of_notMem_tsupport h,mul_zero]

theorem moveDensity_test (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target)
    (ha : ContDiffOn ℝ ∞ a e.source)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.source) :
    ContDiff ℝ ∞ (moveDensity e a f) ∧ HasCompactSupport (moveDensity e a f) ∧
      tsupport (moveDensity e a f) ⊆ e '' tsupport f := by
  have hK := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have hj : e '' tsupport f ⊆ e.target := image_subset_iff.mpr fun _ hx ↦ e.mapsTo (hs hx)
  have ht : tsupport (moveDensity e a f) ⊆ e '' tsupport f :=
    LocalCalculus.indicator_tsupport_subset hK.isClosed (moveDensity_zero e f a)
  refine ⟨LocalCalculus.contDiff_indicator e.open_target hK.isClosed hj ?_
    (moveDensity_zero e f a),hK.of_isClosed_subset (isClosed_tsupport _) ht,ht⟩
  exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn
    (chart_abs_det_smooth e.symm hi he)).mul (ha.comp hi e.symm.mapsTo)).mul
      (hf.comp_contDiffOn hi)

theorem density_change (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (ha : ContDiffOn ℝ ∞ a e.source)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ e.source)
    (v : Chart n → ℂ) :
    densityPair v (moveDensity e a f) = densityPair (fun z ↦ a z * v (e z)) f := by
  let L := e '' tsupport f
  have hL : IsCompact L := hc.image_of_continuousOn (e.continuousOn.mono hs)
  have hl : L ⊆ e.target := image_subset_iff.mpr fun _ hx ↦ e.mapsTo (hs hx)
  have hK : e.symm '' L = tsupport f := by
    ext y
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      rwa [e.left_inv (hs hz)]
    · exact fun hy ↦ ⟨e y,⟨y,hy,rfl⟩,e.left_inv (hs hy)⟩
  have hd : ∀ y ∈ L,HasFDerivWithinAt e.symm (fderiv ℝ e.symm y) L y := fun y hy ↦
    ((hi.contDiffAt (e.open_target.mem_nhds (hl hy))).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have ht := (moveDensity_test e he hi ha hf hc hs).2.2
  unfold densityPair
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := L)
      (fun _ hn ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h ↦ hn (ht h)))),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
      (fun _ hn ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hn))]
  conv_rhs => rw [← hK,integral_image_eq_integral_abs_det_fderiv_smul volume
    hL.measurableSet hd (e.symm.injOn.mono hl)]
  apply setIntegral_congr_fun hL.measurableSet
  intro y hy
  simp only [moveDensity,indicator_of_mem (hl hy),e.right_inv (hl hy),Complex.real_smul]
  ring

end ANNS.EllipticLocal
