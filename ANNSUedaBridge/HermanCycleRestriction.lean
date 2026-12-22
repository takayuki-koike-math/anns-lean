module

public import ANNSUedaBridge.HermanCycleLimit

/-! # ANNS III.3.11. Taking the limit on the axis and inside the strip. -/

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
variable {Uₙ : ℕ → CircleDeg1Liftˣ}

theorem InteriorLimit.interior (b : InteriorLimit f F R) (v : ∀ n, BoundedLift (Uₙ n) (f n) θ R)
    (u : ξ ∈ strip R) : ‖F ξ - (ξ+θ)‖ ≤ 1 :=
  le_of_tendsto ((b.lu.tendsto_at u).sub_const _).norm (Eventually.of_forall fun n =>
    (v n).bound _ (show |ξ.im| < R from u).le)

theorem InteriorLimit.real_limit (b : InteriorLimit f F R) (v : ∀ n, BoundedLift (Uₙ n) (f n) θ R)
    (x : ℝ) : Tendsto (fun n => (Uₙ n:CircleDeg1Lift) x) atTop (𝓝 (F x).re) ∧
      F x = ((F x).re:ℂ) := by
  have a : Tendsto (fun n => ((Uₙ n:CircleDeg1Lift) x:ℂ)) atTop (𝓝 (F x)) :=
    (b.lu.tendsto_at (strip_axis (v 0).pos x)).congr fun n => (v n).real x
  have g : Tendsto (fun n => (Uₙ n:CircleDeg1Lift) x) atTop (𝓝 (F x).re) :=
    (continuous_re.tendsto _).comp a
  exact ⟨g,tendsto_nhds_unique a ((continuous_ofReal.tendsto _).comp g)⟩

theorem InteriorLimit.lift (b : InteriorLimit f F R) (v : ∀ n, BoundedLift (Uₙ n) (f n) θ R) :
    ∃ L : CircleDeg1Lift, ∀ x : ℝ, F x = (L x:ℂ) := by
  have q := b.real_limit v
  refine ⟨⟨⟨fun x : ℝ => (F x).re,?_⟩,?_⟩,fun x => (q x).2⟩
  · exact fun x y l => le_of_tendsto_of_tendsto' (q x).1 (q y).1
      fun n => (Uₙ n:CircleDeg1Lift).monotone l
  · intro x
    exact tendsto_nhds_unique (q (x+1)).1 (((q x).1.add_const 1).congr
      (fun n => ((Uₙ n:CircleDeg1Lift).map_add_one x).symm))
end Herman
end
end ANNS.ChapterIII.Dynamics
