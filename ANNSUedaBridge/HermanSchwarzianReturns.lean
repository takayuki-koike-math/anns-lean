module

public import ANNSUedaBridge.HermanSchwarzianScale

/-! # ANNS III.3.11. Arbitrarily flat returns in the shortest real scale. -/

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
structure FlatReturn (V H : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x E u : ℝ) : Prop where
  minimum : ∃ M, Shortest V H θ n x M
  orbit : FlatOrbit V (delay θ (n+1)) (minLength V θ n x) E u

theorem FlatReturn.arc (d : FlatReturn V H θ n x E u) : Circuit V H θ :=
  d.minimum.choose_spec.arc

theorem FlatReturn.positive (d : FlatReturn V H θ n x E u) : 0 < signedError θ n :=
  d.minimum.choose_spec.positive

theorem Circuit.flat_returns (c : Circuit V H θ) :
    ∃ E, 0 < E ∧ ∀ u, 0 < u → ∀ᶠ i in atTop, ∃ x, FlatReturn V H θ (2*i) x E u := by
  obtain ⟨K,r,s⟩ := c.smooth.schwarzian_bound
  obtain ⟨E,p,o⟩ := c.controls
  refine ⟨E,p,fun u l => ?_⟩
  obtain ⟨M,m,i,j⟩ := amplitude p r l
  filter_upwards [o M m] with k t
  obtain ⟨x,d,a⟩ := t
  exact ⟨x,⟨M,d⟩,a.flatten r s l i j⟩

theorem FlatOrbit.positive (o : FlatOrbit V k t E u) (a : ℝ) (i : ℕ) :
    0 < localScale V t a i := mul_pos o.pos (o.smooth.velocity_pos _ _)

theorem FlatReturn.small (d : FlatReturn V H θ n x E u) : minLength V θ n x ≤ u := by
  simpa only [localScale_start] using d.orbit.bound x 0 (delay_pos d.arc.irr _)
end Herman
end
end ANNS.ChapterIII.Dynamics
