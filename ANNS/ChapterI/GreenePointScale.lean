module

public import ANNS.ChapterI.GreeneSolverEvaluation

/-! # Dilation estimates for germs supported at a point
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open ContDiffMapSupportedIn
variable {n : ℕ} {D K : Compacts (Chart n)} {x v : Chart n} {i : Fin n}
    {T : SmoothSupported.Space D →L[ℝ] ℝ}

abbrev jetSup (b : SmoothSupported.Space D) (j : ℕ) :=
  ‖structureMapCLM ℂ ⊤ j b‖

theorem jetSup_bound (b : SmoothSupported.Space D) (y : Chart n) (j : ℕ) :
    ‖iteratedFDeriv ℝ j b y‖ ≤ jetSup b j := by
  simpa only [structureMapCLM_top_apply] using (structureMapCLM ℂ ⊤ j b).norm_coe_le_norm y

theorem jetSup_finite (T : SmoothSupported.Space D →L[ℝ] ℝ) :
    ∃ m : ℕ,∃ ε : ℝ,0 < ε ∧
      ∀ b : SmoothSupported.Space D,(∀ j ≤ m,jetSup b j ≤ ε) → |T b| < 1 := by
  by_contra! h
  choose b hb ht using fun k ↦ h k ((k:ℝ)+1)⁻¹ (by positivity)
  have hc : Tendsto b atTop (𝓝 0) := by
    rw [(SmoothSupported.frechet D).1.tendsto_nhds]
    intro j ε hε
    have hh := (tendsto_atTop_add_const_right atTop (1:ℝ)
      tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    filter_upwards [eventually_ge_atTop j,hh.eventually (gt_mem_nhds hε)] with k hk he
    rw [sub_zero,ContDiffMapSupportedIn.seminorm_apply]
    exact (hb k j hk).trans_lt he
  have he := ((T.continuous.tendsto 0).comp hc).abs
  rw [map_zero,abs_zero] at he
  obtain ⟨k,hk⟩ := (he.eventually (gt_mem_nhds one_pos)).exists
  exact (ht k).not_gt hk

def zoom (a : SmoothSupported.Space K) (x : Chart n) (t : ℝ) (y : Chart n) :=
  a (t • (y-x))

theorem smooth_zoom (a : SmoothSupported.Space K) (x : Chart n) (t : ℝ) :
    ContDiff ℝ ∞ (zoom a x t) :=
  a.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul t)

theorem zoom_bound (a : SmoothSupported.Space K) (x y : Chart n) (t : ℝ)
    (ht : 1 ≤ t) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (zoom a x t) y‖ ≤ t ^ j * jetSup a j := by
  change ‖iteratedFDeriv ℝ j (fun z ↦ (fun w ↦ a (t • w)) (z-x)) y‖ ≤ _
  rw [iteratedFDeriv_comp_sub (f := fun w ↦ a (t • w)),
    iteratedFDeriv_comp_const_smul t (a.contDiff.of_le (by simp)),norm_smul,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)]
  exact mul_le_mul_of_nonneg_left (jetSup_bound a _ _) (by positivity)

def zoomProduct (a : SmoothSupported.Space K) (b : SmoothSupported.Space D)
    (x : Chart n) (t : ℝ) : SmoothSupported.Space D :=
  ⟨fun y ↦ zoom a x t y * b y,(smooth_zoom a x t).mul b.contDiff,fun y hy ↦ by
    change zoom a x t y * b y = 0
    simp [b.zero_on_compl hy]⟩

def leibnizBound (a : SmoothSupported.Space K) (b : SmoothSupported.Space D) (j : ℕ) :=
  ∑ l ∈ Finset.range (j+1),(j.choose l : ℝ) * jetSup a l * jetSup b (j-l)

theorem leibniz_nonneg (a : SmoothSupported.Space K) (b : SmoothSupported.Space D) (j : ℕ) :
    0 ≤ leibnizBound a b j := by
  unfold leibnizBound jetSup
  apply Finset.sum_nonneg
  intro l _
  positivity

theorem zoomProduct_bound (a : SmoothSupported.Space K) (b : SmoothSupported.Space D)
    (x : Chart n) {t : ℝ} (ht : 1 ≤ t) {j m : ℕ} (hj : j ≤ m) :
    jetSup (zoomProduct a b x t) j ≤ t^m * leibnizBound a b j := by
  apply (BoundedContinuousFunction.norm_le
    (mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (leibniz_nonneg a b j))).mpr
  intro y
  rw [structureMapCLM_top_apply]
  refine (norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (smooth_zoom a x t) b.contDiff y (n := j)
    (by simp)).trans ?_
  rw [leibnizBound,Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hz := (zoom_bound a x y t ht l).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht
      ((Nat.le_of_lt_succ (Finset.mem_range.mp hl)).trans hj)) (norm_nonneg (structureMapCLM ℂ ⊤ l a)))
  have hp : 0 ≤ t^m * jetSup a l := (norm_nonneg _).trans hz
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)) (jetSup_bound b y (j-l))
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hp)).trans
  exact le_of_eq (by ring)

end ANNS.GreeneWu
