module

public import ANNS.ChapterI.CircleEllipticEstimate

/-! # I.8.30 for every scalar elliptic operator on the circle

The one-order gain is derived by solving for the highest derivative using
the actual reciprocal leading coefficient. Lower-order terms already have
one extra order. Iteration and the proved all-order criterion give a single
smooth solution. No regularity or difference-quotient hypothesis is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem scalarElliptic_gain (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)
    (u : Space (k+(m+1))) (v : Space (k+1))
    (hv : lower (Nat.le_succ k) v=sobolevOperator k (m+1) a u) :
    ∃ w : Space ((k+1)+(m+1)),
      lower (Nat.add_le_add_right (Nat.le_succ k) (m+1)) w=u := by
  let R := fun j : Fin (m+1) ↦ a j.castSucc
  let b := reciprocal (a (Fin.last (m+1))) ha
  let u' := lower (show (k+1)+m ≤ k+(m+1) by omega) u
  let z := multiplier (k+1) b (v-sobolevOperator (k+1) m R u')
  have hz : lower (Nat.le_succ k) z=derivative k (m+1) u := by
    dsimp only [z]
    rw [multiplier_lower,map_sub,hv,sobolevOperator_lower]
    dsimp only [u']
    rw [lower_trans]
    exact (sobolevOperator_solve_top k m a ha u).symm
  obtain ⟨w,hw⟩ := derivative_gain k (k+1) (m+1) u z (by
    intro n
    have H := congrArg (fun s : Space k ↦ coefficient k s n) hz
    simpa only [lower_coefficient,derivative_coefficient] using H.symm)
  refine ⟨w,?_⟩
  apply coefficient_injective (k+(m+1))
  rw [lower_coefficient,hw]

theorem scalarElliptic_regular (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)
    (u : Space (k+(m+1))) (f : smoothCircle)
    (hf : sobolevOperator k (m+1) a u=smoothFourierLM k f) :
    ∃ g : smoothCircle,smoothFourierLM (k+(m+1)) g=u ∧ smoothOperator (m+1) a g=f := by
  have hall : ∀ l : ℕ,k ≤ l → ∃ w : Space (l+(m+1)),
      coefficient (l+(m+1)) w=coefficient (k+(m+1)) u ∧
      sobolevOperator l (m+1) a w=smoothFourierLM l f := by
    intro l hl
    induction l,hl using Nat.le_induction with
    | base => exact ⟨u,rfl,hf⟩
    | succ l hl ih =>
        obtain ⟨w,hw,hPw⟩ := ih
        obtain ⟨z,hz⟩ := scalarElliptic_gain l m a ha w (smoothFourierLM (l+1) f) (by
          rw [lower_smooth,hPw])
        refine ⟨z,?_,?_⟩
        · rw [← lower_coefficient (Nat.add_le_add_right (Nat.le_succ l) (m+1)) z,hz,hw]
        · apply lower_injective (Nat.le_succ l)
          rw [sobolevOperator_lower,hz,hPw,lower_smooth]
  obtain ⟨g,hg⟩ := smooth_of_all_sobolev u (by
    intro l
    obtain ⟨w,hw,_⟩ := hall (max k l) (le_max_left _ _)
    refine ⟨lower (show l ≤ max k l+(m+1) by omega) w,?_⟩
    rw [lower_coefficient,hw])
  refine ⟨g,hg,?_⟩
  apply smoothFourierLM_injective k
  rw [← sobolevOperator_smooth,hg,hf]

end ANNS.CircleSobolev
