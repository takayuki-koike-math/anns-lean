module

public import ANNSUedaBridge.HermanCycleRestriction

/-! # ANNS III.3.11. The limit has exactly the prescribed translation number. -/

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
variable {Uₙ : ℕ → CircleDeg1Liftˣ} {T : CircleDeg1Lift}

theorem InteriorLimit.powers (b : InteriorLimit f F R) (v : ∀ n, BoundedLift (Uₙ n) (f n) θ R)
    (g : ∀ x : ℝ, F x = (T x:ℂ)) (k : ℕ) :
    Tendsto (fun n => ((Uₙ n:CircleDeg1Lift)^k) 0) atTop (𝓝 ((T^k) 0)) := by
  have e : Tendsto (fun n => (((Uₙ n:CircleDeg1Lift)^k) 0:ℂ)) atTop (𝓝 ((T^k) 0:ℂ)) := by
    induction k with
    | zero => simp only [pow_zero]; exact tendsto_const_nhds
    | succ k ih =>
      have h := b.apply (strip_axis (v 0).pos _) ih
      rw [g] at h
      simp only [pow_succ',CircleDeg1Lift.mul_apply]
      exact h.congr (fun n => (v n).real _)
  exact (continuous_re.tendsto _).comp e

theorem InteriorLimit.number (b : InteriorLimit f F R) (v : ∀ n, BoundedLift (Uₙ n) (f n) θ R)
    (g : ∀ x : ℝ, F x = (T x:ℂ)) : T.translationNumber = θ := by
  have h (k : ℕ) : dist ((T^k) 0) (k*θ) ≤ 1 := by
    refine le_of_tendsto ((b.powers v g k).dist tendsto_const_nhds) (Eventually.of_forall ?_)
    intro n
    exact (v n).number ▸ (Uₙ n:CircleDeg1Lift).dist_pow_map_zero_mul_translationNumber_le k
  refine (translationNumber_eq_of_dist_bounded (f:=T) (g:=(rigid θ:CircleDeg1Lift)) 2
    (fun k => ?_)).trans (translationNumber_translate _)
  have u := (rigid θ:CircleDeg1Lift).dist_pow_map_zero_mul_translationNumber_le k
  rw [rigid,translationNumber_translate] at u
  apply (dist_triangle_right _ _ (k*θ)).trans
  exact (add_le_add (h k) u).trans (by norm_num)
end Herman
end
end ANNS.ChapterIII.Dynamics
