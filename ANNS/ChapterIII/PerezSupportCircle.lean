module

public import ANNS.ChapterIII.PerezSupportFunction
public import ANNS.ChapterIII.PerezAngleLimits

/-! # ANNS III.3.29. Transporting a missing ball to a radial bound -/

@[expose] public section
noncomputable section
open Set Metric Filter MeasureTheory
open scoped Topology ComplexConjugate Real

namespace ANNS.ChapterIII.Dynamics.Perez
namespace Gap

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
  {u v : ℂ} {y : Circle} {δ : ℝ} {ν : Measure Circle}

/-- Passing from normalized turns to the reflected angle of the inverse
coordinate. No measurability of the a.e. predicate is needed. -/
theorem reflect_ae (hp : Rays.ProjectsLength ν) {P : Circle → Prop}
    (he : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ θ ∂volume.restrict (Ioc (-π) π), P (Circle.exp (-θ)) := by
  unfold Rays.ProjectsLength at hp
  rw [← hp.map_eq] at he
  have h₁ := (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_of_ae_map hp.measurable.aemeasurable he)
  have hπ := Real.pi_pos
  have hπ' : 0 < 2 * π := by positivity
  have h₂ := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ)
    (show -(2*π:ℝ)⁻¹ ≠ 0 from neg_ne_zero.mpr (inv_ne_zero hπ'.ne'))).ae h₁
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_of_ae h₂,ae_restrict_mem measurableSet_Ioo] with θ hθ ht
  rw [smul_eq_mul,neg_mul,inv_mul_eq_div] at hθ
  have hm : -(θ / (2*π)) ∈ Ioc (-(1:ℝ)/2) (-1/2+1) := by
    constructor
    · rw [lt_neg,div_lt_iff₀ hπ']
      linarith [ht.2]
    · rw [neg_le,le_div_iff₀ hπ']
      linarith [ht.1]
  simpa only [mul_neg,mul_div_cancel₀ _ hπ'.ne'] using hθ hm

theorem factor_norm (u : ℂ) (y : Circle) : ‖factor u y‖ = ‖(y:ℂ) - u‖ := by
  have hy : conj (y:ℂ) * y = 1 := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Circle.norm_coe]
    norm_num
  calc
    _ = ‖conj (factor u y) * y‖ := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_conj]
    _ = _ := by rw [factor,map_sub,map_one,map_mul,starRingEnd_self_apply,sub_mul,
      one_mul,mul_assoc,hy,mul_one]

theorem estimate_iff (hh : Exterior K h) (hδ : 0 < δ) (hu : 1 < ‖u‖)
    (hv : 1 < ‖v‖) (hne : u ≠ v) :
    ‖outside h u v‖ ≤ 1/δ ↔ δ * ‖v-u‖ ≤ ‖factor u v‖ * ‖h v - h u‖ := by
  have hU := hh.source_iff.mpr hu
  have hV := hh.source_iff.mpr hv
  have hd : 0 < ‖h v - h u‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr fun e => hne (h.injOn hV hU e).symm)
  have hf := norm_pos_iff.mpr (factor_ne hu hv)
  rw [outside_eq hh hu hv hne,norm_div,norm_div,div_div,
    div_le_div_iff₀ (mul_pos hd hf) hδ, one_mul,mul_comm δ,mul_comm ‖factor u v‖]

theorem radial_bound (hh : Exterior K h) (hδ : 0 < δ) (hu : 1 < ‖u‖)
    {a : ℂ} (ha : Tendsto (fun i => h (radial y i)) atTop (𝓝 a))
    (hd : δ < ‖a - h u‖) :
    ∀ᶠ i in atTop, ‖outside h u (radial y i)‖ ≤ 1/δ := by
  have hy := (radial_angular y).1
  have he : ‖(y:ℂ)‖ < ‖u‖ := by rwa [Circle.norm_coe]
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_apply_ne norm he.ne))
  have h₁ := ((hy.sub_const u).norm).const_mul δ
  have h₂ := ((show Continuous (factor u) from by unfold factor; fun_prop).continuousAt
    |>.tendsto.comp hy).norm.mul (ha.sub_const (h u)).norm
  have hlt : δ * ‖(y:ℂ) - u‖ < ‖factor u y‖ * ‖a - h u‖ := by
    rw [factor_norm,mul_comm δ]
    exact mul_lt_mul_of_pos_left hd hn
  filter_upwards [h₁.eventually_lt h₂ hlt,
    hy.norm.eventually (gt_mem_nhds he)] with i hi hi'
  have hv : 1 < ‖radial y i‖ := by rw [norm_radial]; exact radius_lt i
  exact (estimate_iff hh hδ hu hv (ne_of_apply_ne norm (ne_of_gt hi'))).mpr hi.le

end Gap
end ANNS.ChapterIII.Dynamics.Perez
