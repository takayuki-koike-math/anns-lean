module

public import ANNS.ChapterIII.PerezSupportGeometry
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # ANNS III.3.29. A bounded holomorphic test for a gap in the support

The divided difference of the inverse map removes the simple zero without
choosing a local coordinate. The removable singularity at the origin of the
inverse disc coordinate is treated separately.
-/

@[expose] public section
noncomputable section
open Set Metric Filter Function
open scoped Topology ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez
namespace Gap

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {u v t : ℂ}

def factor (u v : ℂ) := 1 - conj u * v

theorem lower (_hu : 1 < ‖u‖) (hv : 1 < ‖v‖) :
    (‖u‖ - 1) * ‖v‖ ≤ ‖factor u v‖ := by
  have he := norm_sub_norm_le (conj u * v) (1 : ℂ)
  rw [norm_mul,Complex.norm_conj,norm_one,norm_sub_rev] at he
  unfold factor
  linarith

theorem factor_ne (hu : 1 < ‖u‖) (hv : 1 < ‖v‖) : factor u v ≠ 0 :=
  norm_pos_iff.mp ((mul_pos (sub_pos.mpr hu) (zero_lt_one.trans hv)).trans_le (lower hu hv))

def outside (h : OpenPartialHomeomorph ℂ ℂ) (u v : ℂ) :=
  dslope h.symm (h u) (h v) / factor u v

theorem outside_eq (hh : Exterior K h) (hu : 1 < ‖u‖) (hv : 1 < ‖v‖) (hne : u ≠ v) :
    outside h u v = ((v-u) / (h v - h u)) / factor u v := by
  have hu' := hh.source_iff.mpr hu
  have hv' := hh.source_iff.mpr hv
  have he : h v ≠ h u := fun e => hne (h.injOn hv' hu' e).symm
  rw [outside,dslope_of_ne _ he,slope_def_field,h.left_inv hv',h.left_inv hu']

theorem slope_bound (hh : ExteriorHolomorphic K h) (hu : 1 < ‖u‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℂ, 1 < ‖v‖ → ‖dslope h.symm (h u) (h v)‖ ≤ C * ‖v‖ := by
  let f := dslope h.symm (h u)
  have hc : ContinuousAt f (h u) := continuousAt_dslope_same.mpr
    (hh.inverse _ (h.map_source (hh.toExterior.source_iff.mpr hu))).differentiableAt
  obtain ⟨ε,hε,hb⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
  let B := 1 + ‖f (h u)‖
  let D := (1 + ‖u‖) / ε
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  refine ⟨max B D,hB.trans_le (le_max_left _ _),fun v hv => ?_⟩
  change ‖f (h v)‖ ≤ _
  by_cases he : dist (h v) (h u) < ε
  · have ha := hb he
    rw [dist_eq_norm] at ha
    have hx : ‖f (h v)‖ ≤ B := by
      unfold B
      linarith [norm_sub_norm_le (f (h v)) (f (h u))]
    exact hx.trans ((le_max_left B D).trans (le_mul_of_one_le_right
      (hB.le.trans (le_max_left _ _)) hv.le))
  · rw [dist_eq_norm,not_lt] at he
    have he' := hε.trans_le he
    unfold f
    rw [dslope_of_ne _ (sub_ne_zero.mp (norm_pos_iff.mp he')),slope_def_field,
      h.left_inv (hh.toExterior.source_iff.mpr hv),h.left_inv (hh.toExterior.source_iff.mpr hu),
      norm_div]
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right B D) (norm_nonneg v))
    unfold D
    rw [div_mul_eq_mul_div]
    apply div_le_div₀ (by positivity) _ hε he
    nlinarith [norm_sub_le v u, mul_le_mul_of_nonneg_left hv.le (norm_nonneg u)]

theorem outside_bounded (hh : ExteriorHolomorphic K h) (hu : 1 < ‖u‖) :
    ∃ B : ℝ, 0 < B ∧ ∀ v : ℂ, 1 < ‖v‖ → ‖outside h u v‖ ≤ B := by
  obtain ⟨C,hC,he⟩ := slope_bound hh hu
  have hd := sub_pos.mpr hu
  refine ⟨C / (‖u‖ - 1),div_pos hC hd,fun v hv => ?_⟩
  rw [outside,norm_div]
  have hv' := zero_lt_one.trans hv
  calc
    _ ≤ C * ‖v‖ / ((‖u‖ - 1) * ‖v‖) :=
      div_le_div₀ (by positivity) (he v hv) (mul_pos hd hv') (lower hu hv)
    _ = _ := mul_div_mul_right _ _ hv'.ne'

def raw (h : OpenPartialHomeomorph ℂ ℂ) (u t : ℂ) : ℂ := outside h u t⁻¹

def test (h : OpenPartialHomeomorph ℂ ℂ) (u : ℂ) : ℂ → ℂ :=
  update (raw h u) 0 (limUnder (𝓝[≠] (0:ℂ)) (raw h u))

theorem inv_out (ht : t ∈ ball (0:ℂ) 1) (ht' : t ≠ 0) : 1 < ‖t⁻¹‖ := by
  rw [mem_ball,dist_zero_right] at ht
  rw [norm_inv]
  exact one_lt_inv₀ (norm_pos_iff.mpr ht') |>.mpr ht

theorem test_eq (h : OpenPartialHomeomorph ℂ ℂ) (u : ℂ) (ht : t ≠ 0) :
    test h u t = outside h u t⁻¹ := update_of_ne ht _ _

theorem analytic_test (hh : ExteriorHolomorphic K h) (hu : 1 < ‖u‖) :
    DifferentiableOn ℂ (test h u) (ball 0 1) := by
  apply Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds _ zero_lt_one)
  · intro t ht
    have hn : t ≠ 0 := ht.2
    have hv := inv_out ht.1 hn
    have hi : DifferentiableAt ℂ (fun z : ℂ => z⁻¹) t := differentiableAt_inv hn
    have hs := hh.toExterior.source_iff.mpr hv
    have hd := (hh.regular _ hs).differentiableAt.comp t hi
    have he : DifferentiableOn ℂ (dslope h.symm (h u)) h.target :=
      (Complex.differentiableOn_dslope (h.open_target.mem_nhds
        (h.map_source (hh.toExterior.source_iff.mpr hu)))).mpr hh.inverse.differentiableOn
    have ha := (he.differentiableAt (h.open_target.mem_nhds (h.map_source hs))).comp t hd
    have hb : DifferentiableAt ℂ (fun z : ℂ => factor u z⁻¹) t :=
      (differentiableAt_const (1:ℂ)).sub ((differentiableAt_const (conj u)).mul hi)
    exact (ha.div hb (factor_ne hu hv)).differentiableWithinAt
  · obtain ⟨B,_,hb⟩ := outside_bounded hh hu
    refine ⟨B,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hb _ (inv_out ht.1 ht.2)

end Gap
end ANNS.ChapterIII.Dynamics.Perez
