module

public import ANNSUedaBridge.HermanArithmetic

/-! # ANNS III.3.11. Herman numbers and tests by their Gauss tails. -/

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

open Renormalization

/-- Herman condition in the Brjuno function formulation of [Y3].
We explicitly impose convergence, as Lean sets the divergent tsum to 0. -/
def IsHerman (θ : ℝ) : Prop := Irrational θ ∧ IsBrjuno θ ∧ Herman.ConditionH θ

namespace Herman
open Brjuno
variable {θ C : ℝ} {m n : ℕ}

theorem bounded_subsequence (h : Irrational θ) (b : IsBrjuno θ)
    (e : ∀ N : ℕ, ∃ n ≥ N, phi (alpha θ n) ≤ C) : IsHerman θ := by
  refine ⟨h,b,?_⟩
  intro m
  obtain ⟨k,hk⟩ := exists_nat_gt C
  obtain ⟨n,hn,he⟩ := e (m+k)
  refine ⟨n-m,?_⟩
  rw [Nat.add_sub_of_le (by omega : m ≤ n)]
  exact he.trans (hk.le.trans ((Nat.cast_le.mpr (by omega : k ≤ n-m)).trans
    (height_ge (irrational h m) _)))

theorem obstruction (h : Irrational θ)
    (e : ∀ n : ℕ, height θ n < cost θ n) : ¬ IsHerman θ := by
  rintro ⟨_,b,a⟩
  obtain ⟨n,p⟩ := a 0
  have u (n : ℕ) : height (alpha θ 0) n = height θ n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [step h,ih,zero_add,height]
  rw [u,zero_add] at p
  exact (e n).not_ge ((cost_le h b n).trans p)

end Herman
end
end ANNS.ChapterIII.Dynamics
