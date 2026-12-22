module

public import ANNSUedaBridge.HermanCycleObstruction

/-! # ANNS III.3.11. Holomorphic lifts with a uniform displacement bound. -/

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
/-- The fixed upper bound on a whole strip prevents any dependence of
the next loss on the logarithm of the input width. -/
structure BoundedLift (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (θ R : ℝ) : Prop
    extends Wide V F θ R where
  bound : ∀ z ∈ band R, ‖F z - (z+θ)‖ ≤ 1

theorem BoundedLift.bandLift (a : BoundedLift V F θ R) : BandLift V F R :=
  ⟨a.pos,a.hol,a.real⟩

theorem rigid_bounded (p : 0 < R) (θ : ℝ) :
    BoundedLift (rigid θ) (fun z : ℂ => z+θ) θ R := by
  refine ⟨⟨p,fun _ _ => analyticAt_id.add analyticAt_const,
    fun _ _ _ _ => add_right_cancel,fun x => ?_,translationNumber_translate _⟩,?_⟩
  · rw [rigid_apply,ofReal_add,add_comm]
  intro z _
  simp

theorem BoundedLift.trim (a : BoundedLift V F θ R) (u : 0 < r) (t : r ≤ R) :
    BoundedLift V F θ r := by
  have m := band_mono t
  exact ⟨⟨u,a.hol.mono m,a.inj.mono m,a.real,a.number⟩,fun _ l => a.bound _ (m l)⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
