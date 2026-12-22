module

public import ANNSUedaBridge.HermanCycleReverse

/-! # ANNS III.3.11. A complete finite segment retaining the data at all insertion times. -/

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
structure Segment (θ : ℝ) (ν : ℕ → ℝ) (n N : ℕ) (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) : Prop where
  lift : BoundedLift V F (alpha θ n) (ν n)
  marks : ∀ k, n ≤ k → k < N → Hit θ ν k → Mark θ n k F

theorem Schedule.endpoint (s : Schedule θ D R ν) (N : ℕ) :
    ∃ V F, Segment θ ν N N V F := by
  have p := s.step N
  refine ⟨_,_,rigid_bounded (lt_of_lt_of_le zero_lt_one (p.large.trans p.output)) _,?_⟩
  intro k a b
  omega

theorem Schedule.lower (s : Schedule θ D R ν) (b : InverseStep D)
    (a : Segment θ ν (n+1) N V F) : ∃ W G, Segment θ ν n N W G := by
  have h := a.lift
  rw [alpha_succ] at h
  obtain ⟨W,G,p,t⟩ := b (s.step n) h
  rw [inv_inv] at p
  refine ⟨W,G,p,fun k l i u => ?_⟩
  rcases l.eq_or_lt with rfl|v
  · exact t.start s.irr u
  exact t.mark s.irr v (a.marks k v i u)

theorem Schedule.segment (s : Schedule θ D R ν) (b : InverseStep D) (l : n ≤ N) :
    ∃ V F, Segment θ ν n N V F := by
  induction l using Nat.decreasingInduction with
  | self => exact s.endpoint N
  | of_succ n _ ih =>
    obtain ⟨_,_,a⟩ := ih
    exact s.lower b a
end Herman
end
end ANNS.ChapterIII.Dynamics
