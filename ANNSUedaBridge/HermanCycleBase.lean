module

public import ANNSUedaBridge.HermanCycleOrbit

/-! # ANNS III.3.11. Choosing the starting point in a fixed compact rectangle. -/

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
theorem Loop.base (u : Loop F p q r) (v : BandLift V F R) (l : r ≤ R) :
    ∃ z : ℂ, z.re ∈ Icc (0:ℝ) 1 ∧ (∀ i ≤ q, F^[i] z ∈ band r) ∧ F^[q] z = z+p := by
  obtain ⟨_,z,m,e⟩ := u
  refine ⟨z+(↑(-⌊z.re⌋):ℂ),?_,fun i t => ?_,?_⟩
  · rw [add_re,intCast_re,Int.cast_neg,← sub_eq_add_neg]
    exact ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
  · rw [v.iterate_shift _ l m t]
    simpa only [ofReal_intCast] using shifted (m i t) (↑(-⌊z.re⌋):ℝ)
  rw [v.iterate_shift _ l m le_rfl,e,add_right_comm]

theorem Loop.bounded_base (u : Loop F p q r) (v : BandLift V F R) (l : r ≤ R)
    (s : r ≤ 2) :
    ∃ z ∈ closedBall (0:ℂ) 3, (∀ i ≤ q, F^[i] z ∈ band r) ∧ F^[q] z = z+p := by
  obtain ⟨z,b,m,e⟩ := u.base v l
  refine ⟨z,?_,m,e⟩
  have i : |z.im| ≤ r := m 0 (Nat.zero_le _)
  rw [mem_closedBall,dist_zero_right]
  exact (norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_nonneg b.1]; linarith [b.2])
end Herman
end
end ANNS.ChapterIII.Dynamics
