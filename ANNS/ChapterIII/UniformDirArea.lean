module

public import ANNS.ChapterIII.UniformDirApprox

/-! # ANNS III.2.176. Area formula on a single univalent sheet, with no immersion hypothesis. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

open ComplexTangent ComplexGeometry ComplexGeometry.Atlas
open ComplexGeometry.TranslationCurve (chart good_chart_iff)
open ComplexGeometry.Tangent (disk diskAtlas)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Atlas X} {B : Atlas Y} {x i : X} {F : X → ℂ} {G : Y → X}

open MeasureTheory TopologicalSpace
open TranslationCurve (jac)
open Hypersurface (plane)
open scoped ENNReal ContDiff

namespace Surface

variable {p j : X} {S T : Set X} {D : Surface A}

variable {u v : X → ℝ} {W Z : X → ℂ} {h : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]


namespace Dipole

variable (P : Dipole D p)

open Pole

theorem det (hf : DifferentiableAt ℂ f z) :
    |(fderiv ℝ f z).det| = ‖deriv f z‖ ^ 2 := by
  let T := ContinuousLinearMap.toSpanSingleton ℂ (deriv f z)
  have ht : HasFDerivAt f T z := hf.hasDerivAt.hasFDerivAt
  have he : (fderiv ℝ f z).det = ‖T.det‖^2 := by
    rw [(ht.restrictScalars ℝ).fderiv]
    change LinearMap.det (T.toLinearMap.restrictScalars ℝ) = ‖T.det‖ ^ 2
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,Complex.normSq_eq_norm_sq]
  rw [he,abs_of_nonneg (sq_nonneg _),show T.det = deriv f z from
    ContinuousLinearMap.det_toSpanSingleton _]

variable [T1Space X]

theorem area_formula (B : Sheet D.b p P.map) {q : ℂ → ℝ} (hq : Measurable q) :
    ∫ y in B.s, q (P.map y) * P.jac y ∂D.μ = ∫ z in P.map '' B.s, q z := by
  let e := D.c B.base
  let V := e '' B.s
  let f := P.map ∘ e.symm
  have hV := e.isOpen_image_of_subset_source B.isOpen B.subset
  have hv : V ⊆ e.target := (e.mapsTo.mono_left B.subset).image_subset
  have he : e.symm '' V = B.s := e.symm_image_image_of_subset_source B.subset
  have ha (z : ℂ) (hz : z ∈ V) : A.Good P.map (e.symm z) := by
    have h : e.symm z ∈ B.s := he ▸ mem_image_of_mem e.symm hz
    exact P.regular (fun d => B.finite (mem_of_eq_of_mem d.symm h))
  have hd (z : ℂ) (hz : z ∈ V) : DifferentiableAt ℂ f z := by
    have h := (good_chart_iff (e.map_target (hv hz))).mp (ha z hz)
    rw [e.right_inv (hv hz)] at h
    exact h.differentiableAt
  have hi : InjOn f V :=
    B.injective.comp (e.symm.injOn.mono hv) (mapsTo_iff_image_subset.mpr he.subset)
  have hm : Measurable (fun y => q (P.map y) * P.jac y) := (hq.comp P.measurable).mul P.jac_measurable
  have h := integral_symm hV.measurableSet hv hm.aestronglyMeasurable.restrict
  rw [he] at h
  have hf : f '' V = P.map '' B.s := by unfold f; rw [image_comp,he]
  rw [h,← hf,integral_image_eq_integral_abs_det_fderiv_smul volume hV.measurableSet
    (fun z hz => ((hd z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt) hi]
  apply setIntegral_congr_fun hV.measurableSet
  intro z hz
  dsimp only
  rw [det (hd z hz),smul_eq_mul,smul_eq_mul]
  have hj : D.ρ B.base z * P.jac (e.symm z) = ‖deriv f z‖ ^ 2 :=
    jacobian (hv hz) (ha _ hz)
  rw [← hj]
  change _ * (q (f z) * P.jac (e.symm z)) = _
  ring

end Dipole

end Surface

end ANNS.ChapterIII.Uniformization
