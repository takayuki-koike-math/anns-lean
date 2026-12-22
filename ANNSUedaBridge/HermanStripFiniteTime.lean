module

public import ANNSUedaBridge.HermanStripRepresentatives

/-! # ANNS III.3.11. Finite containment and the first exit from a prescribed strip. -/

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
variable {θ r R s t x y : ℝ} {V L : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
  {z w : ℂ} {n m : ℕ}
variable {H J : ℂ → ℂ}

theorem BandLift.finite_time (a : BandLift V F R) (N : ℕ) :
    ∃ t : ℝ, 0 < t ∧ ∀ n ≤ N, MapsTo (F^[n]) (strip t) (strip R) := by
  induction N with
  | zero =>
    refine ⟨R,a.pos,fun n h => ?_⟩
    rw [Nat.eq_zero_of_le_zero h]
    exact mapsTo_id _
  | succ N ih =>
    obtain ⟨t,p,q⟩ := ih
    obtain ⟨w,b,l,d⟩ := a.thinner p
    refine ⟨w,b,?_⟩
    rintro (_|n) e z hz
    · exact (show |z.im| < w from hz).trans_le l
    exact q n (Nat.le_of_succ_le_succ e) (d (show |z.im| < w from hz).le)

/-- All the evaluations preceding the final one take place inside
the prescribed holomorphic domain. -/
def Exit (F : ℂ → ℂ) (R : ℝ) (z : ℂ) (n : ℕ) : Prop :=
  (∀ k < n, F^[k] z ∈ strip R) ∧ F^[n] z ∉ strip R

theorem BandLift.exits (a : BandLift V F R)
    (b : ¬ RotationConjugate V (V:CircleDeg1Lift).translationNumber)
    (p : 0 < t) (N : ℕ) :
    ∃ z ∈ strip t, ∃ n > N, Exit F R z n := by
  obtain ⟨s,q,h⟩ := a.finite_time N
  have y : ∃ n : ℕ, ∃ z ∈ strip (min t s), F^[n] z ∉ strip R := by
    by_contra! u
    exact b (Traps.conjugate ⟨lt_min p q,a.pos,a.axis,a.diff,fun n z l => u n z l⟩)
  obtain ⟨z,hz,d⟩ := Nat.find_spec y
  have c : |z.im| < min t s := hz
  refine ⟨z,c.trans_le (min_le_left _ _),Nat.find y,?_,?_,d⟩
  · exact lt_of_not_ge fun l => d (h _ l (c.trans_le (min_le_right _ _)))
  intro k hk
  by_contra e
  exact Nat.find_min y hk ⟨z,hz,e⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
