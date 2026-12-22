module

public import ANNSUedaBridge.HermanCycleClosed

/-! # ANNS III.3.11. One holomorphic limit retains every prescribed insertion. -/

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
theorem Schedule.limit (s : Schedule θ D R ν) (b : InverseStep D) (p : 2 ≤ ν 0) :
    ∃ U : ℕ → CircleDeg1Liftˣ, ∃ f : ℕ → ℂ → ℂ, ∃ F,
      (∀ n, BoundedLift (U n) (f n) (alpha θ 0) (ν 0)) ∧ InteriorLimit f F (ν 0) ∧
      ∀ k, Hit θ ν k → Mark θ 0 k F := by
  obtain ⟨U,f,v,m⟩ := s.family b
  obtain ⟨φ,j,G,c⟩ := band_montel v
  refine ⟨U ∘ φ,f ∘ φ,G,fun n => v _,c,fun k t => ?_⟩
  have u := ceiling_small s.irr 0 k
  exact c.loop (u.trans_le p) u.le (Uₙ:=U ∘ φ) (fun n => (v _).bandLift)
    (j.tendsto_atTop.eventually (m k t))
end Herman
end
end ANNS.ChapterIII.Dynamics
