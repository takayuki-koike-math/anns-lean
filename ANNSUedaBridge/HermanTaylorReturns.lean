module

public import ANNSUedaBridge.HermanTaylorPropagation

/-! # ANNS III.3.11. The common estimates hold eventually at every prescribed disk and tolerance. -/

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
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
variable {R : ℝ}
/-- A disk and a tolerance are fixed before choosing either return.
The scaled Taylor estimates are uniform in the first point of the orbit. -/
structure ReturnRoom (V H : CircleDeg1Liftˣ) (F : ℂ → ℂ) (θ : ℝ) (n : ℕ)
    (x E u r K R d : ℝ) : Prop where
  returns : FlatReturn V H θ n x E u
  taylor : TaylorControl V F r K
  budget : TaylorRoom r K E (R+1) u d
  size : u ≤ 1/16

theorem TaylorControl.rooms (a : TaylorControl V F r K) (c : Circuit V H θ)
    (p : 0 < R) (l : 0 < d) (m : d ≤ 1) (v : 0 < s) :
    ∃ E u, u ≤ s ∧ ∀ᶠ k in atTop, ∃ x, ReturnRoom V H F θ (2*k) x E u r K R d := by
  obtain ⟨E,_,e⟩ := c.flat_returns
  have j : ∀ᶠ u in 𝓝[>] (0:ℝ), u < min s (1/16) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨u,b,h⟩ := ((taylor_room a.lift.pos a.pos (show 0 < R+1 by linarith) l m E).and j).exists
  refine ⟨E,u,(lt_min_iff.mp h).1.le,?_⟩
  filter_upwards [e u b.small] with k t
  obtain ⟨x,q⟩ := t
  exact ⟨x,q,a,b,(lt_min_iff.mp h).2.le⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
