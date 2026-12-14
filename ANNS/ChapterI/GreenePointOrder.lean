module

public import ANNS.ChapterI.GreenePointScale

/-! # A bound on the order of a continuous point functional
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

theorem jetSup_smul (r : ℝ) (b : SmoothSupported.Space D) (j : ℕ) :
    jetSup (r • b) j = |r| * jetSup b j := by
  have e : r • b = (r : ℂ) • b := by
    ext y
    change r • b y = (r : ℂ) • b y
    exact Complex.real_smul
  rw [e]
  unfold jetSup
  rw [← ContDiffMapSupportedIn.seminorm_apply,← ContDiffMapSupportedIn.seminorm_apply,
    map_smul_eq_mul,Complex.norm_real,Real.norm_eq_abs]

theorem kills_of_zoom (T : SmoothSupported.Space D →L[ℝ] ℝ) :
    ∃ m : ℕ,∀ {K : Compacts (Chart n)} (a : SmoothSupported.Space K)
      (d b : SmoothSupported.Space D) (x : Chart n),
      (∀ t : ℝ,1 ≤ t → T (zoomProduct a d x t) = t^(m+1) * T b) → T b = 0 := by
  obtain ⟨m,ε,hε,hm⟩ := jetSup_finite T
  refine ⟨m,?_⟩
  intro K a d b x hT
  by_contra hb
  have p := abs_pos.mpr hb
  let C := ∑ j ∈ Finset.range (m+1),leibnizBound a d j
  have hc : 0 ≤ C := Finset.sum_nonneg fun j _ ↦ leibniz_nonneg a d j
  let t := 1 + C / (ε * |T b|)
  have ht : 1 ≤ t := le_add_of_nonneg_right (by positivity)
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hc' : C ≤ t * (ε * |T b|) :=
    (div_le_iff₀ (by positivity)).mp (le_add_of_nonneg_left zero_le_one)
  let r := (t^(m+1) * |T b|)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hbound (j : ℕ) (hj : j ≤ m) : jetSup (r • zoomProduct a d x t) j ≤ ε := by
    rw [jetSup_smul,abs_of_pos hr]
    refine (mul_le_mul_of_nonneg_left (zoomProduct_bound a d x ht hj) hr.le).trans ?_
    rw [show r = (t^(m+1) * |T b|)⁻¹ from rfl,inv_mul_le_iff₀ (by positivity)]
    have hl : leibnizBound a d j ≤ C := Finset.single_le_sum
      (f := leibnizBound a d) (fun k _ ↦ leibniz_nonneg a d k) (Finset.mem_range.mpr (by omega))
    exact (mul_le_mul_of_nonneg_left (hl.trans hc') (pow_nonneg ht'.le m)).trans_eq
      (by rw [pow_succ]; ring)
  have ha := hm _ hbound
  rw [map_smul,smul_eq_mul,hT t ht,abs_mul,abs_of_pos hr,abs_mul,
    abs_of_pos (pow_pos ht' _),show r * (t^(m+1) * |T b|) = 1 from
      inv_mul_cancel₀ (by positivity)] at ha
  exact lt_irrefl _ ha

end ANNS.GreeneWu
