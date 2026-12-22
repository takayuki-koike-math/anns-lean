module

public import ANNSUedaBridge.SmallCyclesAngles

/-! # ANNS III.3.14–15, IV.7.4. Dense rational rotations and residual irrational rotations. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIII.SmallCycles
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


open ANNS.ChapterIV.Suspension Polynomial
open Metric
variable {P Q : ℂ[X]} {n m d : ℕ} {μ w : ℂ} {A : ℝ}

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {θ : Angles}

theorem lift_angle (θ : Angles) : ∃ t : ℝ, (t : Angles) = θ :=
  QuotientAddGroup.mk_surjective θ

theorem rational_dense : Dense {a : Angles | IsOfFinAddOrder a} := by
  have hq : DenseRange (fun q : ℚ => ((q:ℝ) : Angles)) :=
    (show Surjective (fun x : ℝ => (x:Angles)) from lift_angle).denseRange.comp
      Rat.denseRange_cast (AddCircle.continuous_mk' 1)
  apply Dense.mono _ hq
  rintro _ ⟨q,rfl⟩
  exact AddCircle.isOfFinAddOrder_iff_exists_rat_eq_div.mpr ⟨q,by rw [div_one]⟩

theorem aperiodic_residual : ∀ᶠ a in residual Angles, Aperiodic (rot a) := by
  have ht : ∀ᶠ a in residual Angles, ∀ q : ℚ, a ≠ ((q:ℝ) : Angles) :=
    eventually_countable_forall.mpr fun _ =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton _)
  filter_upwards [ht] with a ha
  obtain ⟨t,rfl⟩ := lift_angle a
  rw [aperiodic_iff,AddCircle.not_isOfFinAddOrder_iff_forall_rat_ne_div,div_one]
  exact fun q hq => ha q (congrArg (fun x : ℝ => (x : Angles)) hq.symm)

theorem residual_uncountable {D : Set Angles} (hd : D ∈ residual Angles) :
    ¬ D.Countable := by
  intro hc
  have ht : ∀ᶠ a in residual Angles, ∀ t ∈ D, a ≠ t :=
    (eventually_countable_ball hc).mpr fun _ _ =>
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton _)
  obtain ⟨a,ha,h⟩ := (dense_of_mem_residual (inter_mem hd ht)).nonempty
  exact h a ha rfl

theorem rational_index (h : IsOfFinAddOrder θ) (N : ℕ) :
    ∃ n, N < n ∧ rot θ ^ n = 1 := by
  refine ⟨addOrderOf θ * (N+1),?_,(rot_pow _ _).mpr
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_mul_right _ _))⟩
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ h.addOrderOf_pos)

end
end ANNS.ChapterIII.SmallCycles
