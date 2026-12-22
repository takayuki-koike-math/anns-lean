module

public import ANNSUedaBridge.HermanPrefixes

/-! # ANNS III.3.11. Irrationality from an infinite itinerary of the Gauss map. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

open GenContFract

theorem irr_of_positive (p : ∀ i, 0 < alpha θ i) : Irrational θ := by
  have a (n : ℕ) : IntFractPair.stream θ n = some (IntFractPair.of (tail θ n)) := by
    induction n with
    | zero => rfl
    | succ n ih => exact IntFractPair.stream_succ_of_some ih (p n).ne'
  rintro ⟨q,hq⟩
  obtain ⟨n,hn⟩ := (terminates_iff_rat θ).mpr ⟨q,hq.symm⟩
  have w := get?_of_eq_some_of_succ_get?_intFractPair_stream (a (n+1))
  change (GenContFract.of θ).s.get? n = none at hn
  rw [hn] at w
  contradiction

theorem entry_eq (p : ∀ i, 1 ≤ a i) (u₀ : ∀ i, 0 ≤ u i)
    (e : ∀ i, u i * ((a i:ℝ) + u (i+1)) = 1) (i : ℕ) :
    0 < u i ∧ u i < 1 ∧ (u i)⁻¹ = (a i:ℝ) + u (i+1) := by
  have v (n : ℕ) : 0 < u n := (u₀ n).lt_of_ne' (fun h => by
    have m := e n
    rw [h,zero_mul] at m
    exact zero_ne_one m)
  have l : (u i)⁻¹ = (a i:ℝ)+u (i+1) := by
    exact mul_left_cancel₀ (v i).ne' ((mul_inv_cancel₀ (v i).ne').trans (e i).symm)
  refine ⟨v i,(one_lt_inv₀ (v i)).mp ?_,l⟩
  rw [l]
  exact lt_add_of_le_of_pos (by exact_mod_cast p i) (v _)

end Herman
end
end ANNS.ChapterIII.Dynamics
