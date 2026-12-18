module

public import ANNS.Riemann.FiniteGluing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval

/-! # A triangular panel over a parametrized arc of the unit circle

Vertex zero is the cone point. Vertices one and two correspond to the
initial and final points of the arc. A quotient of the parameter square
proves continuity even at the cone point, where the angle is immaterial.
-/

@[expose] public section
noncomputable section
open Set Function Topology Metric ANNS.SimplicialStars

namespace ANNS.Riemann.ConeTriangle

abbrev Triangle := ↥(closedFace (Finset.univ : Finset (Fin 3)))
abbrev Disc := ↥(closedBall (0 : ℂ) 1)

def radius (w : Triangle) : ℝ := w.val 1 + w.val 2

theorem sum_weights (w : Triangle) : w.val 0 + w.val 1 + w.val 2 = 1 := by
  simpa only [Fin.sum_univ_three] using w.property.2.2

theorem radius_eq (w : Triangle) : radius w = 1 - w.val 0 := by
  unfold radius
  linarith only [sum_weights w]

theorem radius_mem (w : Triangle) : radius w ∈ Icc (0 : ℝ) 1 :=
  ⟨add_nonneg (w.property.1 1) (w.property.1 2),
    (radius_eq w).trans_le (sub_le_self _ (w.property.1 0))⟩

theorem radius_zero_iff (w : Triangle) :
    radius w = 0 ↔ w.val 1 = 0 ∧ w.val 2 = 0 :=
  add_eq_zero_iff_of_nonneg (w.property.1 1) (w.property.1 2)

theorem weight_mem (w : Triangle) (j : Fin 3) : w.val j ∈ Icc (0 : ℝ) 1 :=
  ⟨w.property.1 j, (Finset.single_le_sum (f := w.val) (fun i _ => w.property.1 i)
    (Finset.mem_univ j)).trans_eq w.property.2.2⟩

/-- At the cone point use the value zero for the redundant parameter. -/
def angle (w : Triangle) : unitInterval := by
  refine ⟨w.val 2 / radius w, div_nonneg (w.property.1 2) (radius_mem w).1, ?_⟩
  rcases (radius_mem w).1.eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · exact (div_le_one h).mpr (le_add_of_nonneg_left (w.property.1 1))

theorem radius_mul_angle (w : Triangle) : radius w * (angle w).val = w.val 2 := by
  by_cases hz : radius w = 0
  · rw [hz, zero_mul, ((radius_zero_iff w).mp hz).2]
  · exact mul_div_cancel₀ _ hz

/-- Polar parameters on the closed barycentric triangle. -/
def panel (r t : unitInterval) : Triangle := by
  refine ⟨![1 - r.val, r.val * (1 - t.val), r.val * t.val], ?_,
    fun i hi => (hi (Finset.mem_univ i)).elim, ?_⟩
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr r.property.2
    · exact mul_nonneg r.property.1 (sub_nonneg.mpr t.property.2)
    · exact mul_nonneg r.property.1 t.property.1
  · rw [Fin.sum_univ_three]
    change 1 - r.val + r.val * (1 - t.val) + r.val * t.val = 1
    ring

@[simp] theorem panel_zero (r t : unitInterval) : (panel r t).val 0 = 1 - r.val := rfl
@[simp] theorem panel_one (r t : unitInterval) : (panel r t).val 1 = r.val * (1 - t.val) := rfl
@[simp] theorem panel_two (r t : unitInterval) : (panel r t).val 2 = r.val * t.val := rfl

@[simp] theorem radius_panel (r t : unitInterval) : radius (panel r t) = r.val := by
  rw [radius_eq, panel_zero, sub_sub_cancel]

theorem angle_panel (r t : unitInterval) (hr : r.val ≠ 0) : angle (panel r t) = t := by
  apply Subtype.ext
  change (panel r t).val 2 / radius (panel r t) = t.val
  rw [panel_two, radius_panel, mul_div_cancel_left₀ _ hr]

theorem panel_radius_angle (w : Triangle) : panel ⟨radius w, radius_mem w⟩ (angle w) = w := by
  apply Subtype.ext
  funext i
  fin_cases i
  · exact (congrArg (fun r => 1 - r) (radius_eq w)).trans (sub_sub_cancel 1 (w.val 0))
  · change radius w * (1 - (angle w).val) = w.val 1
    rw [mul_sub, mul_one, radius_mul_angle, radius, add_sub_cancel_right]
  · exact radius_mul_angle w

theorem panel_quotient : IsQuotientMap (fun p : unitInterval × unitInterval => panel p.1 p.2) := by
  apply IsQuotientMap.of_surjective_continuous
  · intro w
    exact ⟨(⟨radius w, radius_mem w⟩, angle w), panel_radius_angle w⟩
  · apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun p : unitInterval × unitInterval => 1 - p.1.val)
      fun_prop
    · change Continuous (fun p : unitInterval × unitInterval => p.1.val * (1 - p.2.val))
      fun_prop
    · change Continuous (fun p : unitInterval × unitInterval => p.1.val * p.2.val)
      fun_prop

variable (γ : unitInterval → ℂ) (hnorm : ∀ t, ‖γ t‖ = 1)

include hnorm in
theorem norm_radial (w : Triangle) : ‖radius w • γ (angle w)‖ = radius w := by
  rw [norm_smul, hnorm, mul_one, Real.norm_eq_abs, abs_of_nonneg (radius_mem w).1]

/-- The closed sector over the arc, in actual closed-disc coordinates. -/
def cone (w : Triangle) : Disc :=
  ⟨radius w • γ (angle w), by
    rw [mem_closedBall, dist_zero_right, norm_radial γ hnorm]
    exact (radius_mem w).2⟩

theorem cone_val (w : Triangle) : (cone γ hnorm w).val = radius w • γ (angle w) := rfl

theorem cone_eq_ite (w : Triangle) :
    (cone γ hnorm w).val = if 0 < radius w then radius w • γ (angle w) else 0 := by
  rw [cone_val]
  split
  · rfl
  · rename_i h
    rw [le_antisymm (le_of_not_gt h) (radius_mem w).1, zero_smul]

@[simp] theorem norm_cone (w : Triangle) : ‖(cone γ hnorm w).val‖ = radius w :=
  norm_radial γ hnorm w

@[simp] theorem cone_panel (r t : unitInterval) :
    (cone γ hnorm (panel r t)).val = r.val • γ t := by
  rw [cone_val, radius_panel]
  by_cases h : r.val = 0
  · rw [h, zero_smul, zero_smul]
  · rw [angle_panel r t h]

theorem continuous_cone (hγ : Continuous γ) : Continuous (cone γ hnorm) := by
  apply panel_quotient.continuous_iff.mpr
  apply Continuous.subtype_mk
  change Continuous (fun p : unitInterval × unitInterval => (cone γ hnorm (panel p.1 p.2)).val)
  simp only [cone_panel]
  exact (continuous_subtypeVal.comp continuous_fst).smul (hγ.comp continuous_snd)

theorem cone_injective (hγ : Injective γ) : Injective (cone γ hnorm) := by
  intro w z he
  have hr : radius w = radius z := by
    rw [← norm_cone γ hnorm, ← norm_cone γ hnorm z, he]
  have ha : angle w = angle z := by
    by_cases h : radius w = 0
    · apply Subtype.ext
      change w.val 2 / radius w = z.val 2 / radius z
      rw [← hr, h, div_zero, div_zero]
    · have e := congrArg Subtype.val he
      rw [cone_val, cone_val, ← hr] at e
      exact hγ (smul_right_injective ℂ h e)
  have hr' : (⟨radius w, radius_mem w⟩ : unitInterval) = ⟨radius z, radius_mem z⟩ :=
    Subtype.ext hr
  exact (panel_radius_angle w).symm.trans ((congrArg₂ panel hr' ha).trans (panel_radius_angle z))

theorem cone_zero_iff (w : Triangle) : (cone γ hnorm w).val = 0 ↔ w.val 0 = 1 := by
  rw [← norm_eq_zero, norm_cone, radius_eq, sub_eq_zero, eq_comm]

theorem cone_rim_iff (w : Triangle) : ‖(cone γ hnorm w).val‖ = 1 ↔ w.val 0 = 0 := by
  rw [norm_cone, radius_eq]
  constructor <;> intro h <;> linarith

theorem cone_apex (w : Triangle) (hw : w.val 0 = 1) : (cone γ hnorm w).val = 0 :=
  (cone_zero_iff γ hnorm w).mpr hw

/-- The edge opposite the cone point is parametrized by the last weight. -/
theorem cone_base (w : Triangle) (hw : w.val 0 = 0) :
    (cone γ hnorm w).val = γ ⟨w.val 2, weight_mem w 2⟩ := by
  have hr : radius w = 1 := by rw [radius_eq, hw, sub_zero]
  have ha : angle w = ⟨w.val 2, weight_mem w 2⟩ := by
    apply Subtype.ext
    change w.val 2 / radius w = w.val 2
    rw [hr, div_one]
  rw [cone_val, hr, ha, one_smul]

/-- The side ending at the initial point is a linear radius. -/
theorem cone_start_side (w : Triangle) (hw : w.val 2 = 0) :
    (cone γ hnorm w).val = w.val 1 • γ 0 := by
  have ha : angle w = 0 := by
    apply Subtype.ext
    change w.val 2 / radius w = 0
    rw [hw, zero_div]
  rw [cone_val, ha, radius, hw, add_zero]

/-- The side ending at the final point is a linear radius as well. -/
theorem cone_end_side (w : Triangle) (hw : w.val 1 = 0) :
    (cone γ hnorm w).val = w.val 2 • γ 1 := by
  have hr : radius w = w.val 2 := by rw [radius, hw, zero_add]
  rw [cone_val, hr]
  by_cases hz : w.val 2 = 0
  · rw [hz, zero_smul, zero_smul]
  · have ha : angle w = 1 := by
      apply Subtype.ext
      change w.val 2 / radius w = 1
      rw [hr, div_self hz]
    rw [ha]

@[simp] theorem cone_vertex_zero : (cone γ hnorm (panel 0 0)).val = 0 := by
  rw [cone_panel]
  exact zero_smul ℝ (γ 0)

@[simp] theorem cone_base_panel (t : unitInterval) :
    (cone γ hnorm (panel 1 t)).val = γ t := by
  rw [cone_panel]
  exact one_smul ℝ (γ t)

/-- Two sectors in the same disc only meet at the center or on radii
whose directions are common to the two arcs. -/
theorem cone_eq_iff (δ : unitInterval → ℂ) (hd : ∀ t, ‖δ t‖ = 1) (w z : Triangle) :
    cone γ hnorm w = cone δ hd z ↔
      radius w = radius z ∧ (radius w = 0 ∨ γ (angle w) = δ (angle z)) := by
  constructor
  · intro he
    have hr : radius w = radius z := by rw [← norm_cone γ hnorm, ← norm_cone δ hd z, he]
    refine ⟨hr, or_iff_not_imp_left.mpr fun hn => ?_⟩
    have e := congrArg Subtype.val he
    rw [cone_val, cone_val, ← hr] at e
    exact smul_right_injective ℂ hn e
  · rintro ⟨hr, he⟩
    apply Subtype.ext
    rw [cone_val, cone_val, ← hr]
    rcases he with hz | ha
    · rw [hz, zero_smul, zero_smul]
    · rw [ha]

theorem direction_cone (w : Triangle) (hw : radius w ≠ 0) :
    ‖(cone γ hnorm w).val‖⁻¹ • (cone γ hnorm w).val = γ (angle w) := by
  rw [norm_cone, cone_val, smul_smul, inv_mul_cancel₀ hw, one_smul]

/-- An exact description of the image, including the center. -/
theorem mem_range_cone_iff (z : Disc) :
    z ∈ range (cone γ hnorm) ↔ z.val = 0 ∨ ‖z.val‖⁻¹ • z.val ∈ range γ := by
  constructor
  · rintro ⟨w, rfl⟩
    by_cases hr : radius w = 0
    · exact .inl (by rw [cone_val, hr, zero_smul])
    · exact .inr ⟨angle w, (direction_cone γ hnorm w hr).symm⟩
  · intro h
    by_cases hz : z.val = 0
    · exact ⟨panel 0 0, Subtype.ext ((cone_vertex_zero γ hnorm).trans hz.symm)⟩
    obtain ⟨t, ht⟩ := h.resolve_left hz
    have hr : ‖z.val‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using z.property
    refine ⟨panel ⟨‖z.val‖, norm_nonneg _, hr⟩ t, Subtype.ext ?_⟩
    rw [cone_panel, ht, smul_smul]
    change (‖z.val‖ * ‖z.val‖⁻¹) • z.val = z.val
    rw [mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- Any cover of the unit circle by arcs gives a cover of the closed
disc by their actual triangular panels. -/
theorem cover_disc {P : Type*} (arcs : P → unitInterval → ℂ)
    (hn : ∀ p t, ‖arcs p t‖ = 1)
    (hc : ∀ u : ℂ, ‖u‖ = 1 → ∃ p t, arcs p t = u) (z : Disc) :
    ∃ p w, cone (arcs p) (hn p) w = z := by
  by_cases hz : z.val = 0
  · obtain ⟨p, _⟩ := hc 1 norm_one
    exact ⟨p, (mem_range_cone_iff (arcs p) (hn p) z).mpr (.inl hz)⟩
  have hu : ‖‖z.val‖⁻¹ • z.val‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  obtain ⟨p, t, ht⟩ := hc _ hu
  exact ⟨p, (mem_range_cone_iff (arcs p) (hn p) z).mpr (.inr ⟨t, ht⟩)⟩

end ANNS.Riemann.ConeTriangle
