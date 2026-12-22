module

public import ANNSUedaBridge.HermanTraceCriterion

/-! # ANNS III.3.11. Invariance of global linearizability under the continued fraction shift. -/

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
open CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {θ D s t u r R ε : ℝ} {V W : CircleDeg1Liftˣ} {F G H J : ℂ → ℂ}
  {z w : ℂ} {x : ℝ} {g : Circle ≃ₜ Circle} {μ : Circle} {ℓ : Circle → Circle} {S : Set ℂ}
open Renormalization

theorem RealObstruction.fract (a : RealObstruction θ) : RealObstruction (Int.fract θ) := by
  have q := a.add_integer (-⌊θ⌋)
  rwa [Int.cast_neg,neg_add_eq_sub] at q

theorem RealObstruction.advance (h : Irrational θ) (a : RealObstruction θ)
    (n : ℕ) : RealObstruction (alpha θ n) := by
  induction n with
  | zero => rw [alpha_zero];exact a.fract
  | succ n ih =>
    obtain ⟨T,s,t,b⟩ := ih
    have l := alpha_pos h n
    obtain ⟨ι,p⟩ := s.normalize (by rw [t];exact l)
    rw [alpha_succ]
    exact ⟨_,⟨p.next_hol _,p.next_inv _⟩,p.number t (irrational h _) l,
      fun u => b ((p.iff_conjugate l).mp u)⟩

theorem global_tail_iff (h : Irrational θ) (n : ℕ) :
    GloballyLinearizable (alpha θ n) ↔ GloballyLinearizable θ := by
  refine ⟨fun a => ?_,global_at_tail h n⟩
  rw [global_iff_not_obstruction]
  exact fun v => a.not_obstruction (v.advance h n)
end Herman
end
end ANNS.ChapterIII.Dynamics
