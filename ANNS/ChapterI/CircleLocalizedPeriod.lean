module

public import ANNS.ChapterI.CircleSmoothSections
public import ANNS.ChapterI.OneDimensionalPartials
public import Mathlib.Analysis.Calculus.Deriv.Support

/-! # Localized circle coordinates and integration over one period

The products in the chart Sobolev norm agree with the periodic products
on the interior of a fundamental interval. All their derivatives have
support inside that interval. Consequently their derivative integrals
over the coordinate space equal the genuine periodic integrals.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold Classical

namespace ANNS.CircleStandard

variable (T : ℝ) [Fact (0 < T)]

theorem smallChart_coord_of_period (x : AddCircle T) {t : ℝ}
    (ht : t ∈ Ioc (periodStart T x) (periodStart T x+T))
    (hx : (t : AddCircle T) ∈ (smallChart T x).source) :
    smallChart T x (t : AddCircle T)=coordinate.symm t := by
  apply coordinate.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ioc (smallChart_target_period T x
    ((smallChart T x).map_source hx)) ht).mp
  have h := (smallChart T x).left_inv hx
  rw [smallChart_symm] at h
  exact h

local instance : Fact (0 < 2*Real.pi) := ⟨CircleSobolev.circle_period_pos⟩

def localAngle (f : CircleSobolev.smoothCircle) (i : (anglePartition (2*Real.pi)).Index) : ℝ → ℂ :=
  (bundleCover (2*Real.pi)).sobolevCoordinate (bundlePartition (2*Real.pi))
    (smoothFamily (bundleCover (2*Real.pi)) f) i 0 ∘ coordinate.symm

def periodicProduct (f : CircleSobolev.smoothCircle) (i : (anglePartition (2*Real.pi)).Index)
    (t : ℝ) : ℂ :=
  ((anglePartition (2*Real.pi)).weight i (t : AddCircle (2*Real.pi)) : ℂ)*
    f.val (t : AddCircle (2*Real.pi))

theorem periodicProduct_periodic (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) : Periodic (periodicProduct f i) (2*Real.pi) := by
  intro t
  simp [periodicProduct]

theorem periodicProduct_smooth (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) : ContDiff ℝ ∞ (periodicProduct f i) := by
  have hw := (contMDiff_iff_periodic_lift (2*Real.pi)).mp ((anglePartition (2*Real.pi)).weight i).property
  exact (Complex.ofRealCLM.contDiff.comp hw).mul (CircleSobolev.smoothCircle_contDiff f)

theorem localAngle_smooth (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) : ContDiff ℝ ∞ (localAngle f i) :=
  ((bundleCover (2*Real.pi)).sobolevCoordinate_smooth (bundlePartition (2*Real.pi)) _ i 0).comp
    coordinate.symm.contDiff

theorem localAngle_eq_periodicProduct (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) :
    EqOn (localAngle f i) (periodicProduct f i)
      (Ioc (periodStart (2*Real.pi) ((anglePartition (2*Real.pi)).chart i))
        (periodStart (2*Real.pi) ((anglePartition (2*Real.pi)).chart i)+2*Real.pi)) := by
  intro t ht
  unfold localAngle
  rw [Function.comp_apply,bundle_sobolevCoordinate]
  by_cases hy : coordinate.symm t ∈ ((bundleCover (2*Real.pi)).chart i).target
  · rw [indicator_of_mem hy,ContinuousLinearEquiv.apply_symm_apply]
    rfl
  · rw [indicator_of_notMem hy]
    have hw : (anglePartition (2*Real.pi)).weight i (t : AddCircle (2*Real.pi))=0 := by
      by_contra hn
      have hs := (anglePartition (2*Real.pi)).subordinate i (subset_closure hn)
      have he := smallChart_coord_of_period (2*Real.pi) _ ht hs
      exact hy (he ▸ (smallChart (2*Real.pi) _).map_source hs)
    simp only [periodicProduct,hw,Complex.ofReal_zero,zero_mul]

theorem localAngle_support_period (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) :
    tsupport (localAngle f i) ⊆
      Ioc (periodStart (2*Real.pi) ((anglePartition (2*Real.pi)).chart i))
        (periodStart (2*Real.pi) ((anglePartition (2*Real.pi)).chart i)+2*Real.pi) := by
  let C := bundleCover (2*Real.pi)
  let P := bundlePartition (2*Real.pi)
  have hc : tsupport (C.sobolevCoordinate P (smoothFamily C f) i 0) ⊆ C.sobolevCarrier P i :=
    LocalCalculus.indicator_tsupport_subset (C.sobolevCarrier_compact P i).isClosed
      (C.sobolevRaw_zero P (smoothFamily C f) i 0)
  have hs : tsupport (localAngle f i) ⊆ coordinate.symm ⁻¹' C.sobolevCarrier P i := by
    apply closure_minimal
    · intro t ht
      exact hc (subset_closure ht)
    · exact (C.sobolevCarrier_compact P i).isClosed.preimage coordinate.symm.continuous
  intro t ht
  have h := smallChart_target_period (2*Real.pi) _ (C.sobolevCarrier_subset P i (hs ht))
  simpa only [P,bundlePartition,ContinuousLinearEquiv.apply_symm_apply] using h

theorem iteratedDeriv_support_subset (m : ℕ) (f : ℝ → ℂ) :
    tsupport (iteratedDeriv m f) ⊆ tsupport f := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact tsupport_deriv_subset.trans ih

theorem integral_localAngle_deriv (f : CircleSobolev.smoothCircle)
    (i : (anglePartition (2*Real.pi)).Index) (m : ℕ) :
    (∫ t : ℝ,‖iteratedDeriv m (localAngle f i) t‖^2)=
      ∫ t in 0..2*Real.pi,‖iteratedDeriv m (periodicProduct f i) t‖^2 := by
  let a := periodStart (2*Real.pi) ((anglePartition (2*Real.pi)).chart i)
  have hs := (iteratedDeriv_support_subset m (localAngle f i)).trans (localAngle_support_period f i)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a (a+2*Real.pi))
    (fun t ht ↦ by rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hs h)),norm_zero]; simp),
    ← restrict_Ioo_eq_restrict_Ioc]
  have hd := ((localAngle_eq_periodicProduct f i).mono Ioo_subset_Ioc_self).iteratedDeriv_of_isOpen
    isOpen_Ioo m
  calc
    _ = ∫ t in Ioo a (a+2*Real.pi),‖iteratedDeriv m (periodicProduct f i) t‖^2 :=
      setIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ congrArg (fun z : ℂ ↦ ‖z‖^2) (hd ht))
    _ = ∫ t in a..a+2*Real.pi,‖iteratedDeriv m (periodicProduct f i) t‖^2 := by
      rw [intervalIntegral.integral_of_le (by linarith [CircleSobolev.circle_period_pos]),
        restrict_Ioo_eq_restrict_Ioc]
    _ = _ := by
      have hp : Periodic (fun t ↦ ‖iteratedDeriv m (periodicProduct f i) t‖^2) (2*Real.pi) := by
        intro t
        exact congrArg (fun z : ℂ ↦ ‖z‖^2)
          (CircleOperators.periodic_iteratedDeriv (periodicProduct_periodic f i) m t)
      simpa only [zero_add] using hp.intervalIntegral_add_eq a 0

end ANNS.CircleStandard
