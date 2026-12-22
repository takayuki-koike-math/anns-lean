module

public import ANNSUedaBridge.HermanCycleFinite

/-! # ANNS III.3.11. Each depth has a prescribed orbit for all sufficiently long segments. -/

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
theorem Schedule.family (s : Schedule θ D R ν) (b : InverseStep D) :
    ∃ U : ℕ → CircleDeg1Liftˣ, ∃ f : ℕ → ℂ → ℂ,
      (∀ n, BoundedLift (U n) (f n) (alpha θ 0) (ν 0)) ∧
      ∀ k, Hit θ ν k → ∀ᶠ n in atTop, Mark θ 0 k (f n) := by
  choose U f a using fun N => s.segment b (Nat.zero_le N)
  refine ⟨U,f,fun n => (a n).lift,fun k u => ?_⟩
  filter_upwards [eventually_gt_atTop k] with n v
  exact (a n).marks k (Nat.zero_le k) v u

theorem Schedule.obstruction (s : Schedule θ D R ν) (p : BandLift V F r)
    (m : ∀ k, Hit θ ν k → Mark θ 0 k F) : ¬ RotationConjugate V (alpha θ 0) := by
  apply no_rotation p (irrational s.irr 0)
  intro t u
  obtain ⟨N,a⟩ := eventually_atTop.1 ((ceiling_vanish θ 0).eventually (gt_mem_nhds u))
  obtain ⟨k,l,e⟩ := s.often N
  exact ⟨_,_,Loop.weaken (m k e) (le_of_lt (a k l))⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
