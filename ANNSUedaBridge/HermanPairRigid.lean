module

public import ANNSUedaBridge.HermanPairPeriods

/-! # ANNS III.3.11. The factor in a linearizing coordinate is a translation. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem factor_rigid {B : CircleDeg1Lift} (h : Irrational α) (e : Continuous B)
    (p : ∀ t : ℝ, B ((W:CircleDeg1Lift) t) = B t + α)
    (j : ∀ t : ℝ, (W:CircleDeg1Lift) ((Q:CircleDeg1Lift) t) = (Q:CircleDeg1Lift) (t+α)) :
    ∃ k : ℝ, ∀ t, B ((Q:CircleDeg1Lift) t) = k + t := by
  let f (t : ℝ) := B ((Q:CircleDeg1Lift) t)-t
  have c : Continuous f := (e.comp (toOrderIso Q).continuous).sub continuous_id
  have a : Periodic f 1 := by
    intro t
    simp only [f,map_add_one]
    ring
  have b : Periodic f α := by
    intro t
    simp only [f,← j t,p]
    ring
  refine ⟨f 0,fun t => ?_⟩
  rw [← two_periods c h a b t]
  exact (sub_add_cancel _ t).symm
end Herman
end
end ANNS.ChapterIII.Dynamics
