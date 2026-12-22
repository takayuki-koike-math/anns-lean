module

public import ANNSUedaBridge.HermanCycleUnivalent

/-! # ANNS III.3.11. The inverse step suffices for producing non-linearizable maps on the requested strips. -/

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
theorem Schedule.counterexample (s : Schedule θ D R ν) (b : InverseStep D)
    (p : 0 < r) (l : r+2 < R) :
    ∃ V F, BoundedLift V F (alpha θ 0) r ∧ ¬ RotationConjugate V (alpha θ 0) := by
  obtain ⟨U,f,F,v,g,m⟩ := s.limit b (by linarith [s.first])
  obtain ⟨V,j⟩ := g.bounded v p (l.trans_le s.first)
  exact ⟨V,F,j,s.obstruction j.bandLift m⟩

theorem InverseStep.late (b : InverseStep D) (l : 1 ≤ D)
    (h : Irrational θ) (o : ¬ IsHerman θ) (p : 0 < r) (N : ℕ) :
    ∃ m ≥ N, ∃ V F, BoundedLift V F (alpha θ m) r ∧ ¬ RotationConjugate V (alpha θ m) := by
  obtain ⟨m,e,_,s⟩ := non_herman_schedule h o l (r+3) N
  refine ⟨m,e,?_⟩
  have q := s.counterexample b p (by linarith)
  rwa [shift h,Nat.add_zero] at q
end Herman
end
end ANNS.ChapterIII.Dynamics
