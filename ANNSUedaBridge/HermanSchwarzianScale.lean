module

public import ANNSUedaBridge.HermanSchwarzianBound

/-! # ANNS III.3.11. One choice of scale for the real and complex estimates. -/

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
variable {f g : ℝ → ℝ} {K : ℝ}
/-- A quantitative choice of the upper bound on the return length
suffices both for the local scales and for the nonlinearities. -/
structure FlatOrbit (V : CircleDeg1Liftˣ) (k : ℕ) (t E u : ℝ) : Prop where
  smooth : SmoothPair V
  pos : 0 < t
  rate : 0 < E
  small : 0 < u
  bound : ∀ a : ℝ, ∀ i < k, localScale V t a i ≤ u
  total : ∀ a : ℝ, ∀ i ≤ k, ∑ j ∈ Finset.range i, localScale V t a j ≤ E
  flat : ∀ i ≤ k, ∀ a, |bend V i t a| ≤ u

theorem ScaleControl.flatten (d : ScaleControl V k t E M)
    (p : 0 < K) (b : ∀ x, |schwarzian (V:CircleDeg1Lift) x| ≤ K) (w : 0 < u)
    (l : E*M ≤ u) (v : 2*K*(E^2*M) ≤ u^2) : FlatOrbit V k t E u := by
  refine ⟨d.smooth,d.pos,d.rate,w,fun a i h => (d.bound a i h).trans l,
    fun a _ h => d.partial a h,fun i h a => ?_⟩
  have r := sq_le_sq.mp ((d.bend_sq p b h a).trans v)
  rwa [abs_of_pos w] at r

theorem amplitude (p : 0 < E) (o : 0 < K) (w : 0 < u) :
    ∃ M, 0 < M ∧ E*M ≤ u ∧ 2*K*(E^2*M) ≤ u^2 := by
  let M := min (u/E) (u^2/(2*K*E^2))
  refine ⟨M,by unfold M; positivity,?_,?_⟩
  · rw [mul_comm,← le_div_iff₀ p]
    exact min_le_left _ _
  rw [← mul_assoc,mul_comm,← le_div_iff₀ (by positivity)]
  exact min_le_right _ _
end Herman
end
end ANNS.ChapterIII.Dynamics
