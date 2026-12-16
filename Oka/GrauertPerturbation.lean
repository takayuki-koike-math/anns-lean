module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A relative perturbation argument. An auxiliary space may be a closed
subspace of a product of Banach spaces. No topology or Hausdorff condition
on the cokernel is used. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {G L H A : Type} [AddCommGroup G] [TopologicalSpace G]
variable [T2Space G] [IsTopologicalAddGroup G]


/-- Neumann series with a separate estimate for each defining seminorm. -/
theorem neumann {ι : Type} {T : ι → Type} [∀ i, NormedAddCommGroup (T i)]
    [∀ i, CompleteSpace (T i)] (j : G →+ ∀ i, T i) (hj : Topology.IsClosedEmbedding j)
    (v : G →+ G) (hv : Continuous v)
    (h : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x, ‖j (v x) i‖ ≤ c * ‖j x i‖)
    (x : G) : ∃ z, x = z - v z := by
  let a (n : ℕ) := v^[n] x
  let s (n : ℕ) := ∑ k ∈ Finset.range n, a k
  have hs (i : ι) : Summable (fun k => j (a k) i) := by
    obtain ⟨c,hc,hc',e⟩ := h i
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one hc hc').mul_right ‖j x i‖)
    intro k
    induction k with
    | zero => simp [a]
    | succ k ih =>
      have he : a (k+1) = v (a k) := Function.iterate_succ_apply' v k x
      rw [he,pow_succ',mul_assoc]
      exact (e _).trans (mul_le_mul_of_nonneg_left ih hc)
  let y (i : ι) := ∑' k, j (a k) i
  have lim : Tendsto (j ∘ s) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [Function.comp_apply,s,map_sum,Finset.sum_apply]
      using (hs i).hasSum.tendsto_sum_nat
  obtain ⟨z,hz⟩ := hj.isClosed_range.mem_of_tendsto lim
    (Eventually.of_forall fun n => ⟨s n,rfl⟩)
  have hz' : Tendsto s atTop (𝓝 z) := hj.tendsto_nhds_iff.mpr (hz ▸ lim)
  have step (n : ℕ) : s (n+1) = x + v (s n) := by
    simp only [s,map_sum,Finset.sum_range_succ',a,Function.iterate_succ_apply',
      Function.iterate_zero_apply]
    rw [add_comm]
  have he : z = x + v z := by
    apply tendsto_nhds_unique (hz'.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def,step] using
      (tendsto_const_nhds (x := x)).add ((hv.tendsto z).comp hz')
  exact ⟨z,by rw [eq_sub_iff_add_eq,← he]⟩

variable [AddCommGroup L] [AddCommGroup H] [Ring A] [Module A H]

/-- A possibly infinite factorization. The operator on the auxiliary space is
split up to a small tail. The estimate concerns this operator before passing
to any quotient, and does not require a continuous splitting of the boundary map. -/
structure Perturbation (A : Type) [Ring A] [Module A H] (b : L →+ H) {I : Type} [Fintype I] (t : I → H) where
  G : Type
  grp : AddCommGroup G
  top : TopologicalSpace G
  haus : @T2Space G top
  add : @IsTopologicalAddGroup G top grp.toAddGroup
  ι : Type
  T : ι → Type
  ng : ∀ i, NormedAddCommGroup (T i)
  complete : ∀ i, CompleteSpace (T i)
  j : G →+ ∀ i, T i
  embedding : Topology.IsClosedEmbedding j
  π : G →+ H
  u : G →+ G
  v : G →+ G
  lift : ∀ z, ∃ y, π z - π (u z) = b y
  head : ∀ z, ∃ a : I → A, π (u z - v z) = ∑ i, a i • t i
  cont : Continuous v
  tail : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ z, ‖j (v z) i‖ ≤ c * ‖j z i‖

theorem perturb {I : Type} [Fintype I] {b : L →+ H} {t : I → H}
    (P : Perturbation (A := A) b t) (x : H) (hx : (∃ z, P.π z = x)) :
    ∃ (y : L) (a : I → A), x = b y + ∑ i, a i • t i := by
  let _ := P.grp
  let _ := P.top
  let _ := P.haus
  let _ := P.add
  let _ := P.ng
  let _ := P.complete
  obtain ⟨l,rfl⟩ := hx
  obtain ⟨z,hz⟩ := neumann P.j P.embedding P.v P.cont P.tail l
  obtain ⟨y,hy⟩ := P.lift z
  obtain ⟨a,ha⟩ := P.head z
  refine ⟨y,a,?_⟩
  rw [hz,← hy,← ha,map_sub,map_sub]
  abel

end Oka.Grauert
