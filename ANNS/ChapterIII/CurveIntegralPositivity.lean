module

public import ANNS.ChapterIII.CurveMetricCorrection

/-! # ANNS v1.2, III.2.177. The curvature-integral criterion on a compact Riemann surface

We use the normalization of (196), with the input metric on the given
line bundle arbitrary. The positive metric need not be the input metric.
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


variable (L : HolBundle.Object A 1) (h k : L.data.Metric)

private theorem positive_density {m : ℕ} (hm : m = 1) {w : Alg m}
    (hw : Fundamental.Positive w) : 0 < density m w := by
  rw [← hw.recover,single_density hm]
  exact hw.read_pos.det_pos

private theorem div_re_pos {z w : ℂ} (hz : 0 < z) (hw : 0 < w) : 0 < (z / w).re := by
  obtain ⟨zh,zi⟩ := Complex.pos_iff.mp hz
  obtain ⟨wh,_⟩ := Complex.pos_iff.mp hw
  rw [Complex.div_re,← zi,zero_mul,zero_div,add_zero]
  exact div_pos (mul_pos zh wh) (Complex.normSq_pos.mpr hw.ne')

theorem value_pos (hp : h.IsPositive) (x : X) :
    0 < (Hodge.value G (L.data.asBase (h.chernReal ⊤)) x).re := by
  obtain ⟨a,hx⟩ := L.data.displays_cover x
  rw [Hodge.value_eq G _ ⟨a,le_top⟩ hx,localDensity,quotient]
  have hd : a.dim = 1 := (Atlas.dim_eq a.admitted (a.source hx)).symm.trans (b x)
  have hv := positive_density hd (hp a x hx)
  rw [h.iCurvature_eq a hx,real_read _ _ le_top hx,map_smul,smul_eq_mul] at hv
  refine div_re_pos ?_ ((a.baseMetric G).pos _ (a.to_domain hx)).det_pos
  let d := density a.dim (Bidegree.evaluate a.domain (a.e x) ((h.chernReal ⊤).val ⟨a,le_top⟩))
  have ht : ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) := by push_cast; rfl
  have ht' : 0 < (2 * Real.pi : ℝ) := by positivity
  change 0 < d
  change 0 < 2 * (Real.pi : ℂ) * d at hv
  rw [← ht,Complex.pos_iff,Complex.re_ofReal_mul,Complex.im_ofReal_mul] at hv
  exact Complex.pos_iff.mpr ⟨pos_of_mul_pos_right hv.1 ht'.le,
    ((mul_eq_zero.mp hv.2.symm).resolve_left ht'.ne').symm⟩

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

theorem integrable_chern :
    Integrable (Hodge.value G (L.data.asBase (h.chernReal ⊤))) (dV G) :=
  Carried.integrable G (fun _ _ _ hf ↦ False.elim (hf trivial)) isCompact_univ

theorem integral_independent :
    Hodge.integral G (L.data.asBase (h.chernReal ⊤)) =
      Hodge.integral G (L.data.asBase (k.chernReal ⊤)) := by
  let v := L.data.asBase (k.realPrimitive h ⊤)
  have hs := Hodge.stokes G v (K := univ) (fun _ _ _ hf ↦ False.elim (hf trivial))
    isCompact_univ
  have he (x : X) : Hodge.value G v.exterior x =
      Hodge.value G (L.data.asBase (h.chernReal ⊤)) x -
      Hodge.value G (L.data.asBase (k.chernReal ⊤)) x := by
    have er : v.exterior = L.data.asBase (h.chernReal ⊤ - k.chernReal ⊤) :=
      congrArg L.data.asBase (k.exact_difference h ⊤)
    obtain ⟨a,hx⟩ := L.data.displays_cover x
    rw [er]
    have ev :
        (L.data.asBase (h.chernReal ⊤ - k.chernReal ⊤)).val ⟨a,le_top⟩ =
          (L.data.asBase (h.chernReal ⊤)).val ⟨a,le_top⟩ -
          (L.data.asBase (k.chernReal ⊤)).val ⟨a,le_top⟩ := rfl
    simp only [Hodge.value_eq G _ ⟨a,le_top⟩ hx,localDensity,quotient,ev,map_sub,sub_div]
  unfold Hodge.integral at hs
  simp_rw [he] at hs
  rw [integral_sub (integrable_chern G L h) (integrable_chern G L k)] at hs
  exact sub_eq_zero.mp hs

theorem integral_pos [Nonempty X] (hp : h.IsPositive) :
    0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re := by
  have hint := integrable_chern G L h
  have hr : (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re =
      ∫ x, (Hodge.value G (L.data.asBase (h.chernReal ⊤)) x).re ∂dV G :=
    (integral_re hint).symm
  rw [hr]
  apply (integral_pos_iff_support_of_nonneg (fun x ↦ (value_pos G L h hp x).le) hint.re).mpr
  have he : Function.support (fun x ↦ (Hodge.value G (L.data.asBase (h.chernReal ⊤)) x).re)
      = univ := eq_univ_of_forall fun x ↦ (value_pos G L h hp x).ne'
  rw [he]
  exact (ENNReal.toReal_pos_iff.mp (measureReal_univ_pos (μ := dV G))).1

variable [ConnectedSpace X]

/-- III.2.177, positivity of the line bundle tested in an arbitrary metric. -/
theorem positive_iff_integral :
    (∃ g : L.data.Metric, g.IsPositive) ↔
      0 < (Hodge.integral G (L.data.asBase (h.chernReal ⊤))).re := by
  refine ⟨?_,positive_of_integral G L h⟩
  rintro ⟨g,hg⟩
  rw [integral_independent G L h g]
  exact integral_pos G L g hg

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
