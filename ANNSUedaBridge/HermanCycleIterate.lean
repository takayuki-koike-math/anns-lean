module

public import ANNSUedaBridge.HermanCycleMontel

/-! # ANNS III.3.11. Convergence of moving finite orbits and closed bounds on their heights. -/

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
open Brjuno Renormalization
variable {θ x y z D C A B R r s t u v w L : ℝ} {m n k i j N : ℕ}
open CircleKAM CircleDeg1Lift Complex
variable {V W U : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ} {a b d h ξ ζ : ℂ} {q p : ℕ}
  {f : ℕ → ℂ → ℂ} {ν : ℕ → ℝ}
variable {uₙ : ℕ → ℂ}

theorem InteriorLimit.iterate (b : InteriorLimit f F R) (l : r < R)
    (a : ∀ᶠ n in atTop, ∀ i ≤ q, (f n)^[i] (uₙ n) ∈ band r)
    (v : Tendsto uₙ atTop (𝓝 ξ)) (k : ℕ) (t : k ≤ q) :
    Tendsto (fun n => (f n)^[k] (uₙ n)) atTop (𝓝 (F^[k] ξ)) ∧ F^[k] ξ ∈ band r := by
  induction k with
  | zero =>
    exact ⟨v,le_of_tendsto ((continuous_im.tendsto _).comp v).abs
      (a.mono (fun _ h => h _ t))⟩
  | succ k ih =>
    obtain ⟨j,m⟩ := ih (Nat.le_of_succ_le t)
    have u : Tendsto (fun n => (f n)^[k+1] (uₙ n)) atTop (𝓝 (F^[k+1] ξ)) := by
      simp only [iterate_succ_apply']
      exact b.apply (lt_of_le_of_lt (show |(F^[k] ξ).im| ≤ r from m) l) j
    exact ⟨u,le_of_tendsto ((continuous_im.tendsto _).comp u).abs
      (a.mono (fun _ h => h _ t))⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
