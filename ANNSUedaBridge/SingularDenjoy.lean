module

public import ANNSUedaBridge.SingularAnalytic
public import ANNS.ChapterIII.CircleDenjoy

/-! # ANNS III.3.11. III.3.2 and the Denjoy conjugacy for the sine family. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace SingularAngle
open CircleDeg1Lift
variable {a b t x y r δ ε : ℝ} {F H : CircleDeg1Lift} {p : ℤ} {q m i n : ℕ}

/-- Continuity comes directly from the finite-iterate version of III.3.2. -/
theorem angle_continuous : Continuous angle := by
  apply continuous_iff_seqContinuous.mpr
  intro v t hv
  apply translationNumber_tendsto_of_iterates (F := fun j => lift (v j)) (f := lift t)
  intro n
  simp only [coe_pow]
  exact (iterates n 0).continuousAt.tendsto.comp hv

/-- Normalize the conjugating lift at zero. Use the no-collapse part of
III.3.3 before passing to the quotient, retaining the exact translation. -/
theorem normalized (hi : Irrational (angle t)) (ht : angle t ∈ Ioo (0:ℝ) 1) :
    ∃ V : CircleDeg1Liftˣ, (V : CircleDeg1Lift) 0 = 0 ∧ Factor t V := by
  obtain ⟨H,h₀,_,hu,hv⟩ := real_semiconjugacy (f := diffeo t) hi
  have hf : ContDiff ℝ 2 (diffeo t : CircleDeg1Lift) := (analytic t).contDiff
  have hg : Differentiable ℝ (↑(diffeo t)⁻¹ : CircleDeg1Lift) :=
    fun x => (inverse_analytic t x (mem_univ _)).differentiableAt
  have k := Denjoy.no_collapsed_interval (H := H) (diffeo t) hf hg hi ht 0
    (by intro x; rw [Int.cast_zero,add_zero]; exact hv x)
  exact ⟨(isUnit_iff_bijective.mpr (show Bijective H from ⟨k.injective,hu⟩)).unit,h₀,hv⟩

theorem all_intervals (hab : a < b) (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∃ (t : ℝ) (V : CircleDeg1Liftˣ), angle t ∈ Ioo a b ∧ Irrational (angle t) ∧
      (V : CircleDeg1Lift) 0 = 0 ∧ Factor t V ∧ Singular V ∧
      ∀ H, Factor t H → ¬ AbsolutelyContinuousOnInterval H 0 1 := by
  obtain ⟨t,ht,hi,hs⟩ := select angle_continuous hab
  obtain ⟨V,h₀,hv⟩ := normalized hi ⟨ha.trans_lt ht.1,ht.2.trans_le hb⟩
  exact ⟨t,V,ht,hi,h₀,hv,hs V hv,fun _ e => (hs _ e).not_ac⟩

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
