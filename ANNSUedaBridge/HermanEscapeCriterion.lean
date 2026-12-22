module

public import ANNSUedaBridge.HermanGrowthCases

/-! # ANNS III.3.11. Equivalence with the width test on every tail of the rotation number. -/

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
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}

/-- Quantification over the Gauss tails in the original condition
allows the comparison to begin at any late, sufficiently wide stage. -/
theorem escape_criterion (h : Irrational θ) (b : IsBrjuno θ) :
    IsHerman θ ↔
      ∀ (m : ℕ) (v : ℕ → ℝ) (C : ℝ), Tendsto v atTop atTop → 1 ≤ C →
      (∀ᶠ n in atTop, Growth C (cost θ (m+n)) (v n) (v (n+1))) →
      ∀ (M : ℝ) (N : ℕ), ∃ n ≥ N, M * (1 + phi (alpha θ (m+n))) ≤ v n := by
  constructor
  · intro a m v C l p g M N
    have d : IsHerman (alpha θ m) := by
      refine ⟨irrational h _,brjuno_shift h b _,?_⟩
      intro n
      obtain ⟨k,q⟩ := a.2.2 (m+n)
      exact ⟨k,by rw [shift h,shift h,← Nat.add_assoc]; exact q⟩
    have j : ∀ᶠ n in atTop, Growth C (cost (alpha θ m) n) (v n) (v (n+1)) := by
      filter_upwards [g] with n hn
      rwa [cost,shift h]
    obtain ⟨n,hn,e⟩ := width_overtakes d l p j M N
    rw [shift h] at e
    exact ⟨n,hn,e⟩
  · intro a
    refine ⟨h,b,?_⟩
    intro m
    have l : Tendsto (height (alpha θ m)) atTop atTop :=
      tendsto_atTop_mono (height_ge (irrational h m)) tendsto_natCast_atTop_atTop
    have j : ∀ᶠ n in atTop, Growth 1 (cost θ (m+n))
        (height (alpha θ m) n) (height (alpha θ m) (n+1)) := by
      apply Eventually.of_forall
      intro n
      have t := height_growth (alpha θ m) n
      rwa [cost,shift h] at t
    obtain ⟨k,_,e⟩ := a m _ 1 l le_rfl j 1 0
    exact ⟨k,by linarith⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
