module

public import ANNS.ChapterIII.CountingLelongPoints

/-! # ANNS III.2.103. Finitely many poles of fixed logarithmic strength on a smaller disk -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open InnerProductSpace
open scoped Laplacian ENat

variable {f : ℂ → ℂ} {z : ℂ} {w : ℂ → WithBot ℝ} {U : Set ℂ}

theorem disk_finite (ho : IsOpen U) (hw : SubharmonicOn w U)
    (hc : 0 < c) {x y : ℂ} (hR : 0 < R)
    (hi : closedBall x R ⊆ U) (hy : y ∈ ball x (R/4)) (hd : w y ≠ ⊥)
    (hm : ∀ z ∈ sphere x R,w z ≤ (M : WithBot ℝ)) :
    {p ∈ ball x (R/4) | Rate w p c}.Finite := by
  let b := c/2
  have hb : 0 < b := half_pos hc
  let A := -b * Real.log ((3*R/4)^2)
  let B := -b * Real.log ((R/2)^2)
  have hB : A < B := by
    apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos hb)
    exact Real.log_lt_log (by positivity)
      (pow_lt_pow_left₀ (by linarith : R/2 < 3*R/4) (by positivity) (by decide))
  obtain ⟨d,he⟩ := WithBot.ne_bot_iff_exists.mp hd
  have hdy : y ∈ closedBall x R := mem_closedBall.mpr (by linarith [mem_ball.mp hy])
  let S := {p ∈ ball x (R/4) | Rate w p c ∧ y ≠ p}
  suffices hS : S.Finite by
    apply (hS.insert y).subset
    rintro p ⟨hp,ht⟩
    rcases eq_or_ne y p with rfl|hn
    · exact mem_insert _ _
    exact mem_insert_of_mem _ ⟨hp,ht,hn⟩
  by_contra hS
  obtain ⟨k,hk⟩ := exists_nat_gt ((M - d) / (B - A))
  obtain ⟨t,ht,hf,he'⟩ := (show S.Infinite from hS).exists_subset_ncard_eq k
  have hs (p) (hp : p ∈ hf.toFinset) : p ∈ S := ht (hf.mem_toFinset.mp hp)
  have hl (p) (hp : p ∈ hf.toFinset) : y ≠ p ∧ B ≤ -b * logSqDist p y := by
    obtain ⟨hp',_,hn⟩ := hs p hp
    have hh : ‖y - p‖ ≤ R/2 := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right y p x,mem_ball.mp hp',mem_ball.mp hy]
    exact ⟨hn,mul_le_mul_of_nonpos_left
      (Real.log_le_log (pow_pos (norm_sub_pos_iff.mpr hn) 2)
        (pow_le_pow_left₀ (norm_nonneg _) hh 2)) (neg_nonpos.mpr hb.le)⟩
  have hu (p) (hp : p ∈ hf.toFinset) (z) (hz : z ∈ sphere x R) :
      z ≠ p ∧ -b * logSqDist p z ≤ A := by
    have hh : 3*R/4 ≤ ‖z-p‖ := by
      rw [← dist_eq_norm]
      linarith [dist_triangle z p x,mem_ball.mp (hs p hp).1,mem_sphere.mp hz]
    exact ⟨norm_sub_pos_iff.mp (lt_of_lt_of_le (by positivity) hh),
      mul_le_mul_of_nonpos_left (Real.log_le_log (by positivity)
        (pow_le_pow_left₀ (by positivity) hh 2)) (neg_nonpos.mpr hb.le)⟩
  have h := pole_card_bound ho hw hb.le (half_lt_self hc) hi hdy he.le hm hf.toFinset
    (fun p hp ↦ (hs p hp).2.1) hl hu
  rw [← Set.ncard_eq_toFinset_card t hf,he'] at h
  linarith [(div_lt_iff₀ (sub_pos.mpr hB)).mp hk]

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
