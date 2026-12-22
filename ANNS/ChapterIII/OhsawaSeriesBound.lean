module

public import ANNS.ChapterIII.OhsawaDifferences

/-! # ANNS III.2.196. Geometric series of bounded coefficients and weak measurements. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1770000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4800
open Filter Set Function Topology
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {V Y : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]

theorem series_map (L : V →ₗ[ℂ] Y) (x y : ℕ → V) (m : ℕ) :
    L (seriesSum x y m) = seriesSum (L ∘ x) (L ∘ y) m := by
  simp only [seriesSum,map_sum,map_smul,map_sub,Function.comp_apply]

theorem series_bound (x y : ℕ → F) {M : ℝ} (d : ∀ i, ‖x i‖ ≤ M ∧ ‖y i‖ ≤ M) (i : ℕ) :
    ‖factor i • (x i-y i)‖ ≤ (1/2 : ℝ)^i * (M+M) := by
  rw [norm_smul,factor_norm]
  exact mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add (d i).1 (d i).2)) (by positivity)

theorem series_limit [CompleteSpace F] (x y : ℕ → F) {M : ℝ}
    (d : ∀ i, ‖x i‖ ≤ M ∧ ‖y i‖ ≤ M) :
    ∃ z, Tendsto (seriesSum x y) atTop (𝓝 z) ∧ ‖z‖ ≤ 4*M := by
  have e := (hasSum_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right (M+M)
  have s := Summable.of_norm_bounded e.summable (series_bound x y d)
  refine ⟨_,s.hasSum.tendsto_sum_nat,?_⟩
  exact (s.hasSum.norm_le_of_bounded e (series_bound x y d)).trans_eq (by ring)

theorem series_exists [CompleteSpace F] (x y : ℕ → F) {M : ℝ}
    (d : ∀ᶠ i in atTop, ‖x i‖ ≤ M ∧ ‖y i‖ ≤ M) :
    ∃ z, Tendsto (seriesSum x y) atTop (𝓝 z) := by
  have e := (summable_geometric_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)).mul_right (M+M)
  have s : Summable (fun i => factor i • (x i-y i)) := by
    apply Summable.of_norm_bounded_eventually e
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [d] with i hi
    rw [norm_smul,factor_norm]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add hi.1 hi.2)) (by positivity)
  exact ⟨_,s.hasSum.tendsto_sum_nat⟩

end ANNS.ChapterIII.Ohsawa.ClosedRange
