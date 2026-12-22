module

public import ANNS.ChapterIII.CupRetractSimplex

/-! # Limits of rescaled secants and orientations of small affine simplices -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5400

open Set Function Filter TopologicalSpace
open scoped Classical Topology
namespace ANNS.ChapterIII.IntersectionCup.Scaled
open SmoothRetract
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {ι : Type} {l : Filter ι} {t : ι → ℝ}

section Secants
variable {x v : E} {y z : ι → E}

/-- The endpoints may approach x at unrelated rates. Only their difference
is assumed to converge after rescaling. -/
theorem secant_tendsto {f : E → F} {D : E →L[ℝ] F}
    (h : HasStrictFDerivAt f D x) (ht : ∀ᶠ i in l, 0 < t i)
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hv : Tendsto (fun i => (t i)⁻¹ • (y i - z i)) l (𝓝 v)) :
    Tendsto (fun i => (t i)⁻¹ • (f (y i) - f (z i))) l (𝓝 (D v)) := by
  have hD : Tendsto (fun i => D ((t i)⁻¹ • (y i - z i))) l (𝓝 (D v)) :=
    (D.continuous.tendsto v).comp hv
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := (ε / 2) / (‖v‖ + 1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [ht,(hy.prodMk_nhds hz).eventually (h.isLittleO.bound hc),
    hv.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖)),
    Metric.tendsto_nhds.mp hD _ (half_pos hε)] with i hi hb he hd
  change ‖f (y i) - f (z i) - D (y i - z i)‖ ≤ c * ‖y i - z i‖ at hb
  change ‖(t i)⁻¹ • (y i - z i)‖ < ‖v‖ + 1 at he
  refine lt_of_le_of_lt (dist_triangle _ (D ((t i)⁻¹ • (y i - z i))) _)
    (lt_of_lt_of_eq (add_lt_add ?_ hd) (add_halves ε))
  rw [dist_eq_norm,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi)]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hi)] at he
  calc
    _ ≤ (t i)⁻¹ * (c * ‖y i - z i‖) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = c * ((t i)⁻¹ * ‖y i - z i‖) := mul_left_comm _ _ _
    _ < c * (‖v‖ + 1) := mul_lt_mul_of_pos_left he hc
    _ = ε / 2 := div_mul_cancel₀ _ (by positivity)

variable [l.NeBot]

theorem secant_fixed {G : E → E} {D : E →L[ℝ] E}
    (h : HasStrictFDerivAt G D x) (ht : ∀ᶠ i in l, 0 < t i)
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hv : Tendsto (fun i => (t i)⁻¹ • (y i - z i)) l (𝓝 v))
    (hfy : ∀ᶠ i in l, G (y i) = y i) (hfz : ∀ᶠ i in l, G (z i) = z i) :
    D v = v := by
  refine tendsto_nhds_unique ((secant_tendsto h ht hy hz hv).congr' ?_) hv
  filter_upwards [hfy,hfz] with i h1 h2
  simp only [h1,h2]

theorem secant_zero {f : E → F} {D : E →L[ℝ] F}
    (h : HasStrictFDerivAt f D x) (ht : ∀ᶠ i in l, 0 < t i)
    (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 x))
    (hv : Tendsto (fun i => (t i)⁻¹ • (y i - z i)) l (𝓝 v))
    (he : ∀ᶠ i in l, f (y i) = f (z i)) :
    D v = 0 := by
  refine tendsto_nhds_unique ((secant_tendsto h ht hy hz hv).congr' ?_) tendsto_const_nhds
  filter_upwards [he] with i hi
  simp only [hi,sub_self,smul_zero]

end Secants

section Orientation
variable {p : ℕ} {u : Fin (p+1) → E} {v : ι → Fin (p+1) → E} {a : ι → E}
    {D : E →L[ℝ] ModelSpace p} {B : ι → E →L[ℝ] ModelSpace p}

theorem blend_injective
    (hu : LinearIndependent ℝ (fun j : Fin p => D (u j.succ - u 0))) :
    Injective (D.comp (blendLinear u)) := by
  intro x y he
  have h : (D.comp (blendLinear u)) (x-y) = 0 := by rw [map_sub,he,sub_self]
  simp only [ContinuousLinearMap.comp_apply,blendLinear_apply,map_sum,map_smul] at h
  funext i
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hu (x-y) h i)

theorem blend_det_ne_zero
    (hu : LinearIndependent ℝ (fun j : Fin p => D (u j.succ - u 0))) :
    (D.comp (blendLinear u)).det ≠ 0 := by
  rw [ContinuousLinearMap.det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  exact blend_injective hu

theorem blend_scale (v : Fin (p+1) → E) (a : E) (r : ℝ) :
    blendLinear (fun j => r • (v j - a)) = r • blendLinear v := by
  ext x
  simp only [smul_apply,blendLinear_apply,← smul_sub,
    sub_sub_sub_cancel_right,Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem blend_tendsto (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j))) :
    Tendsto (fun i => (t i)⁻¹ • blendLinear (v i)) l (𝓝 (blendLinear u)) := by
  have hc : Continuous (fun w : Fin (p+1) → E => blendLinear w) := by
    unfold blendLinear
    fun_prop
  have hw : Tendsto (fun i j => (t i)⁻¹ • (v i j - a i)) l (𝓝 u) :=
    tendsto_pi_nhds.mpr hv
  exact ((hc.tendsto u).comp hw).congr (fun i => blend_scale _ _ _)

theorem blend_comp_tendsto (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hB : Tendsto B l (𝓝 D)) :
    Tendsto (fun i => (t i)⁻¹ • (B i).comp (blendLinear (v i))) l
      (𝓝 (D.comp (blendLinear u))) := by
  have hc : Continuous (fun q : (E →L[ℝ] ModelSpace p) × (ModelSpace p →L[ℝ] E) =>
      q.1.comp q.2) := by fun_prop
  refine ((hc.tendsto _).comp (hB.prodMk_nhds (blend_tendsto hv))).congr ?_
  intro i
  ext x
  simp

/-- Convergence of the rescaled Jacobian determinant, without a nonsingularity assumption. -/
theorem blend_det_tendsto (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hB : Tendsto B l (𝓝 D)) :
    Tendsto (fun i => ((t i)⁻¹)^p * ((B i).comp (blendLinear (v i))).det) l
      (𝓝 (D.comp (blendLinear u)).det) := by
  refine (ContinuousLinearMap.continuous_det.continuousAt.tendsto.comp
    (blend_comp_tendsto hv hB)).congr ?_
  intro i
  change LinearMap.det ((t i)⁻¹ • ((B i).comp (blendLinear (v i))).toLinearMap) = _
  rw [LinearMap.det_smul,Module.finrank_pi,Fintype.card_fin]

theorem eventually_blend_sign (ht : ∀ᶠ i in l, 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hB : Tendsto B l (𝓝 D))
    (hu : LinearIndependent ℝ (fun j : Fin p => D (u j.succ - u 0))) :
    ∀ᶠ i in l, 0 < (D.comp (blendLinear u)).det * ((B i).comp (blendLinear (v i))).det := by
  have hd := (blend_det_tendsto hv hB).const_mul (D.comp (blendLinear u)).det
  filter_upwards [ht,hd.eventually (lt_mem_nhds (mul_self_pos.mpr (blend_det_ne_zero hu)))]
    with i hi h
  rw [mul_left_comm] at h
  exact pos_of_mul_pos_right h (by positivity)

theorem eventually_blend_det_ne_zero (ht : ∀ᶠ i in l, 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hB : Tendsto B l (𝓝 D))
    (hu : LinearIndependent ℝ (fun j : Fin p => D (u j.succ - u 0))) :
    ∀ᶠ i in l, ((B i).comp (blendLinear (v i))).det ≠ 0 :=
  (eventually_blend_sign ht hv hB hu).mono fun _ h => right_ne_zero_of_mul h.ne'

theorem eventually_blend_injective (ht : ∀ᶠ i in l, 0 < t i)
    (hv : ∀ j, Tendsto (fun i => (t i)⁻¹ • (v i j - a i)) l (𝓝 (u j)))
    (hB : Tendsto B l (𝓝 D))
    (hu : LinearIndependent ℝ (fun j : Fin p => D (u j.succ - u 0))) :
    ∀ᶠ i in l, Injective ((B i).comp (blendLinear (v i))) := by
  filter_upwards [eventually_blend_det_ne_zero ht hv hB hu] with i hi
  rw [ContinuousLinearMap.det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot] at hi
  exact hi

end Orientation

end ANNS.ChapterIII.IntersectionCup.Scaled
