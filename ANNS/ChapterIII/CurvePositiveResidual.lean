module

public import ANNS.ChapterIII.CurveUnitaryCriterion

/-! # ANNS v1.2, III.2.177. Removing the zero-integral part of a curvature form

The scalar multiple of the fundamental form is real. The remainder has
a global real potential by the compact Kähler ∂∂̄ lemma.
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


theorem omega_coeff (a : (line A).Display) :
    coeff a le_top (volumeForm G) = (omegaForm G (line A) ⊤).val ⟨a,le_top⟩ :=
  congrArg (fun u : (line A).BaseForm ⊤ ↦ u.val ⟨a,le_top⟩) (scalar_volumeForm G)

theorem volume_real : bar (volumeForm G) = volumeForm G := by
  apply coeff_ext
  intro a ha
  rw [coeff_bar,omega_coeff]
  apply Bidegree.evaluate_ext
  intro z hz
  rw [evaluate_bar,show Bidegree.evaluate _ z _ = _ from omega_val G ⟨a,le_top⟩ ⟨z,hz⟩]
  exact (formula_95_real _).mpr ((a.baseMetric G).pos z hz).isHermitian

variable [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [ConnectedSpace X]

/-- The correction needed for a positive curvature metric. -/
theorem positive_residual (w : Sections A ⊤ 1 1) (hr : bar w = w)
    (hp : 0 < (evaluate G w).re) :
    ∃ t : ℝ, 0 < t ∧ ∃ f : Sections A ⊤ 0 0,
      bar f = f ∧ w - (t : ℂ) • volumeForm G = Complex.I • hessian f := by
  let V := evaluate G (volumeForm G)
  have hV : V ≠ 0 := eval_ne_zero G
  let c := evaluate G w / V
  have he : evaluate G w = c * V := (div_mul_cancel₀ _ hV).symm
  have hz : evaluate G (w - c • volumeForm G) = 0 := by
    rw [map_sub,map_smul,smul_eq_mul]
    exact sub_eq_zero.mpr he
  obtain ⟨u,hu⟩ := (zero_iff G _).mp hz
  have hc : conj c = c := by
    have e := stokes_hol G (bar u)
    rw [Smooth.hol_bar,hu,map_sub,map_smulₛₗ,hr,volume_real,map_sub,map_smul,smul_eq_mul] at e
    exact mul_right_cancel₀ hV ((sub_eq_zero.mp e).symm.trans he)
  have hcr : (c.re : ℂ) = c := Complex.conj_eq_iff_re.mp hc
  have hpos : 0 < c.re := by
    have eq : evaluate G w = (c.re : ℂ) * ((dV G).real univ : ℂ) :=
      he.trans (congrArg₂ (· * ·) hcr.symm (eval_volume G))
    rw [eq,← Complex.ofReal_mul,Complex.ofReal_re] at hp
    exact pos_of_mul_pos_left hp measureReal_nonneg
  refine ⟨c.re,hpos,?_⟩
  rw [hcr]
  apply lemma_2_125_real G G.kahler_curve (exact_of_zero G _ hz)
  rw [map_sub,map_smulₛₗ,hr,volume_real]
  exact congrArg (fun t : ℂ ↦ w - t • volumeForm G) hc


end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
