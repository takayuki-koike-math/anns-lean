module

public import ANNSUedaBridge.SingularFamily

/-! # ANNS III.3.11. Escape from a closed interval without a fixed point. -/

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

theorem escape {g : ℝ → ℝ} (h : Continuous g) (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, g x ≠ x) :
    ∃ n : ℕ, b < g^[n] a ∨ g^[n] b < a := by
  have hc : Continuous (fun x => g x - x) := h.sub continuous_id
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc.continuousOn
  obtain ⟨v,hv,hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.continuousOn
  have d : 0 < g u - u ∨ g v - v < 0 := by
    by_contra! hh
    obtain ⟨z,hz,e⟩ := (convex_Icc a b).isPreconnected.intermediate_value hu hv
      hc.continuousOn (show 0 ∈ Icc _ _ from hh)
    exact hf z hz (sub_eq_zero.mp e)
  by_contra! nh
  rcases d with l|l
  · have w (n : ℕ) : a + n*(g u-u) ≤ g^[n] a := by
      induction n with
      | zero => simp
      | succ n ih =>
        have ht := hm (show g^[n] a ∈ Icc a b from
          ⟨by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)],(nh n).1⟩)
        rw [iterate_succ_apply',Nat.cast_succ]
        simp only [Set.mem_ofPred_eq] at ht
        linarith
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(g u-u))
    linarith [(div_lt_iff₀ l).mp hn,w n,(nh n).1]
  have w (n : ℕ) : g^[n] b ≤ b + n*(g v-v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ht := hM (show g^[n] b ∈ Icc a b from
        ⟨(nh n).2,by nlinarith [(Nat.cast_nonneg (α:=ℝ) n)]⟩)
      rw [iterate_succ_apply',Nat.cast_succ]
      simp only [Set.mem_ofPred_eq] at ht
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/(-(g v-v)))
  linarith [(div_lt_iff₀ (neg_pos.mpr l)).mp hn,w n,(nh n).2]

end SingularAngle
end
end ANNS.ChapterIII.Dynamics
