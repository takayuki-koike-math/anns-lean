module

public import ANNS.ChapterI.RegularSubmersion

/-! # I.8.67. Change of transverse coordinates as an actual germ -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.SmoothSlices

variable {Z V : Type*} [TopologicalSpace Z] [TopologicalSpace V]

/-- Formula (56), when the transitions are induced by actual charts on a single base. -/
def chain (a : ℕ → OpenPartialHomeomorph Z V) : ℕ → V → V
  | 0 => id
  | k+1 => (a (k+1)) ∘ (a k).symm ∘ chain a k

theorem chain_germ (a : ℕ → OpenPartialHomeomorph Z V) (n : ℕ) (q : Z)
    (ha : ∀ k ≤ n,q ∈ (a k).source) :
    chain a n =ᶠ[𝓝 (a 0 q)] ((a n) ∘ (a 0).symm) := by
  have h₀ := ha 0 (Nat.zero_le _)
  induction n with
  | zero =>
    filter_upwards [(a 0).open_target.mem_nhds ((a 0).map_source h₀)] with x hx
    exact ((a 0).right_inv hx).symm
  | succ n ih =>
    have h : Tendsto (a 0).symm (𝓝 (a 0 q)) (𝓝 q) := by
      simpa only [(a 0).left_inv h₀] using ((a 0).continuousAt_symm ((a 0).map_source h₀)).tendsto
    filter_upwards [ih (fun k hk ↦ ha k (by omega)),
      h.eventually ((a n).open_source.eventually_mem (ha n (by omega)))] with v hv hz
    simp only [chain,comp_apply,hv,(a n).left_inv hz]

theorem closed_chain (a : ℕ → OpenPartialHomeomorph Z V) (n : ℕ) (q : Z)
    (ha : ∀ k ≤ n,q ∈ (a k).source) (hc : a n=a 0) :
    chain a n =ᶠ[𝓝 (a 0 q)] id := by
  refine (chain_germ a n q ha).trans ?_
  rw [hc]
  filter_upwards [(a 0).open_target.mem_nhds ((a 0).map_source (ha 0 (Nat.zero_le n)))]
    with v hv
  exact (a 0).right_inv hv

variable {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
    {f : M → N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ,E) ∞ M]
    [IsManifold 𝓘(ℝ,F) ∞ N] in
/-- Formula (55) has no dependence on the tangential coordinates. -/
theorem Projection.transverse_change {p q : M} (P : Projection E F f p) (Q : Projection E F f q)
    {x : M} (hp : x ∈ P.box.source) (hq : x ∈ Q.box.source) :
    (Q.box x).1=transverse F (f q) ((transverse F (f p)).symm (P.box x).1) := by
  have ht : (P.box x).1=transverse F (f p) (f x) := P.proj x hp
  rw [ht,(transverse F (f p)).left_inv (P.maps hp)]
  exact Q.proj x hq

end ANNS.SmoothSlices
