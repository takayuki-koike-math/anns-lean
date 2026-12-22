module

public import ANNS.ChapterIII.HopfQuotient

/-! # ANNS III.2.129. The closed fundamental shell and the proper action -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

def height : C(P,ℝ) := ⟨fun x ↦ ((chart ha hb).symm x).2, (chart ha hb).symm.continuous.snd⟩

theorem height_chart (v : S) (t : ℝ) : height ha hb (chart ha hb (v,t)) = t := by
  change ((chart ha hb).symm (chart ha hb (v,t))).2 = _
  rw [Homeomorph.symm_apply_apply]

theorem height_step (x y : P) (k : ℤ) (h : y.val = a^k • x.val) :
    height ha hb y = height ha hb x + k := by
  obtain ⟨v,t,rfl⟩ := exists_chart ha hb x
  rw [show y = chart ha hb (v,t+k) from Subtype.ext (h.trans (translate ha hb v t k).symm),
    height_chart,height_chart]

include ha hb in
theorem proper_action (K : Set P) (hc : IsCompact K) :
    Set.Finite (Set.ofPred fun k : ℤ ↦ ∃ x ∈ K, ∃ y ∈ K, y.val = a^k • x.val) := by
  have h := hc.image (height ha hb).continuous
  obtain ⟨m,hm⟩ := h.bddBelow
  obtain ⟨M,hM⟩ := h.bddAbove
  refine (Set.finite_Icc ⌊m-M⌋ ⌈M-m⌉).subset ?_
  rintro k ⟨x,hx,y,hy,he⟩
  have := height_step ha hb x y k he
  have xl := hm (mem_image_of_mem (height ha hb) hx)
  have xu := hM (mem_image_of_mem (height ha hb) hx)
  have yl := hm (mem_image_of_mem (height ha hb) hy)
  have yu := hM (mem_image_of_mem (height ha hb) hy)
  exact ⟨Int.floor_le_floor (show m-M ≤ (k:ℝ) by linarith) |>.trans (by simp),
    le_trans (by simp) (Int.ceil_le_ceil (show (k:ℝ) ≤ M-m by linarith))⟩

theorem chart_norm (v : S) (t : ℝ) :
    ‖(chart ha hb (v,t)).val‖ = Real.exp (t * Real.log a) := by
  rw [chart_val,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    mem_sphere_zero_iff_norm.mp v.property,mul_one]

include ha hb in
theorem shell (x : P) : ∃ k : ℤ, ‖a^k • x.val‖ ∈ Icc a 1 := by
  obtain ⟨v,t,rfl⟩ := exists_chart ha hb x
  refine ⟨-⌊t⌋,?_⟩
  rw [← translate ha hb,chart_norm,Int.cast_neg,← sub_eq_add_neg]
  have ht : 0 ≤ t - ⌊t⌋ := sub_nonneg.mpr (Int.floor_le _)
  have hl : t - ⌊t⌋ ≤ 1 := by linarith [Int.lt_floor_add_one t]
  constructor
  · exact le_trans (Real.exp_log ha).symm.le (Real.exp_le_exp.mpr
      (by nlinarith [Real.log_neg ha hb]))
  · exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (Real.log_neg ha hb).le)

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
