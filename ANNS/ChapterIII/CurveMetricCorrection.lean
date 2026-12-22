module

public import ANNS.ChapterIII.CurvePositiveResidual
public import ANNS.ChapterIII.KodairaShift

/-! # ANNS v1.2, III.2.177. Correcting a line metric by a real potential

With the first Chern normalization i/(2π), the squared length is rescaled
by exp(2π f). We keep the resulting metric on the original line bundle.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6500
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 270000

open CategoryTheory TopologicalSpace Opposite Set
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open Dolbeault Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth
open AnalyticGeometry.Potentials.FlatLines MeasureTheory
open OneOne HodgeVolume Filter ComplexTangent
open scoped Topology Classical ComplexOrder ComplexConjugate ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
  {p q : ℕ} {b : A.Pure 1} (G : Fundamental.Metric b)


open Flatness
variable (L : HolBundle.Object A 1) (h : L.data.Metric)

def correction (f : Sections A ⊤ 0 0) (x : X) := -(2 * Real.pi * (valueFunction f x).re)

theorem correction_smooth (f : Sections A ⊤ 0 0) :
    A.RealCOn ∞ (correction f) univ := by
  intro x _
  obtain ⟨d,hx⟩ := (line A).displays_cover x
  apply (Atlas.realC_iff d.admitted (d.source hx)).mpr
  have hv := (Smooth.value_smooth f ⟨d,le_top⟩).contDiffAt
    (d.domain.isOpen.mem_nhds (d.to_domain hx))
  exact (contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp _ hv)).neg

def correct (f : Sections A ⊤ 0 0) : L.data.Metric :=
  LineWeights.shift h (correction_smooth f)

theorem correct_weight (f : Sections A ⊤ 0 0) (a : L.data.Display)
    {x : X} (hx : x ∈ a.base) :
    (correct L h f).weight a x = adjusted h a f x :=
  LineWeights.shift_weight h (correction_smooth f) a hx

theorem correct_field (f : Sections A ⊤ 0 0) (hr : bar f = f) (a : L.data.Display) :
    (correct L h f).φ a = field h a f := by
  apply Bidegree.scalar_ext
  intro z hz
  rw [field_value h a f hr hz,(correct L h f).phi_apply a ⟨z,hz⟩,
    correct_weight L h f a (a.from_domain hz)]

theorem correct_curvature (f : Sections A ⊤ 0 0) (hr : bar f = f) (a : L.data.Display) :
    chernScale • (correct L h f).lineTheta a =
      coeff (sameChart a) le_top (curvature h - Complex.I • hessian f) := by
  have hc : chernScale * (2 * (Real.pi : ℂ)) = Complex.I :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  rw [map_sub,Flatness.curvature_local h a,map_smul,hessian,LinearMap.comp_apply,coeff_hol,coeff_anti,
    ← function_column,Metric.lineTheta_partial,Metric.lineTheta_partial]
  change chernScale • onForms a.domain .hol (onForms a.domain .anti
      (Connection.scalar a.domain ((correct L h f).φ a))) = _
  rw [correct_field L h f hr,field,map_sub,map_smul,map_sub,map_smul,map_sub,map_smul,
    smul_sub,smul_smul,hc]
  rfl

private theorem pp_scale {m : ℕ} (M : Mat m) (s : ℝ) :
    ppForm singleRow (s • M) = s • ppForm singleRow M := by
  simp only [ppForm, Matrix.smul_apply, Finset.smul_sum, smul_assoc]

theorem corrected_positive {f : Sections A ⊤ 0 0} {t : ℝ}
    (ht : 0 < t) (hr : bar f = f)
    (he : curvature h - (t : ℂ) • volumeForm G = Complex.I • hessian f) :
    (correct L h f).IsPositive := by
  intro a x hx
  let z : a.domain := ⟨a.e x,a.to_domain hx⟩
  have e := correct_curvature L h f hr a
  rw [← he,sub_sub_cancel,map_smul,omega_coeff] at e
  rw [(correct L h f).iCurvature_eq a hx,real_read _ a le_top hx]
  change Fundamental.Positive ((2 * (Real.pi : ℂ)) •
    Bidegree.evaluate a.domain (a.e x) (chernScale • (correct L h f).lineTheta a))
  have ev : Bidegree.evaluate a.domain (a.e x) ((omegaForm G (line A) ⊤).val ⟨sameChart a,le_top⟩) =
      ppForm singleRow (((sameChart a).baseMetric G).m z.val) :=
    omega_val G ⟨sameChart a,le_top⟩ z
  rw [e,map_smul,ev]
  have hs : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [hs,Complex.coe_smul,Complex.coe_smul,← pp_scale,← pp_scale]
  exact (Fundamental.positive_iff _).mpr
    ((((sameChart a).baseMetric G).pos z.val z.property).smul ht |>.smul (by positivity))

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

theorem positive_of_integral
    (hp : 0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re) :
    ∃ k : L.data.Metric, k.IsPositive := by
  rw [← evaluate_curvature G L h] at hp
  obtain ⟨t,ht,f,hr,he⟩ := positive_residual G _ (curvature_real h) hp
  exact ⟨_,corrected_positive G L h ht hr he⟩

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
