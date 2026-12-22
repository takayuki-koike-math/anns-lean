module

public import ANNS.ChapterIII.FiberNormalizedCoboundary

/-! # ANNS III.2.207–208. Sparse series on a prescribed subsequence and their exact convergence threshold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1790000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Sharp

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
open Set Function Filter Topology
open scoped Real Topology
variable {d f u v t : ℕ → ℝ} {C D a b c : ℝ} {n : ℕ}
variable {k : ℕ → ℕ} {R ρ : ℝ}

def sparse (k : ℕ → ℕ) (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m ∈ Set.range k then f m else 0

theorem sparse_at (k : ℕ → ℕ) (f : ℕ → ℝ) (j : ℕ) : sparse k f (k j) = f (k j) :=
  ite_eq_left ⟨j,rfl⟩

theorem sparse_off (h : n ∉ Set.range k) : sparse k f n = 0 := ite_eq_right h

theorem sparse_sum (hk : StrictMono k) (off : ∀ n, n ∉ Set.range k → t n = 0)
    (q : 0 ≤ c) (r : c < 1) (b : ∀ᶠ j in atTop, ‖t (k j)‖ ≤ c ^ k j) :
    Summable t := by
  obtain ⟨N,h⟩ := eventually_atTop.1 b
  refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one q r) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (k N)] with n hn
  by_cases e : n ∈ Set.range k
  · obtain ⟨j,rfl⟩ := e
    exact h j (hk.le_iff_le.mp hn)
  rw [off n e,norm_zero]
  exact pow_nonneg q _

theorem sparse_geometric (hk : StrictMono k) (off : ∀ n, n ∉ Set.range k → t n = 0)
    (e : ∀ j, t (k j) = u j ^ k j) (p : ∀ j, 0 ≤ u j)
    (l : Tendsto u atTop (𝓝 a)) (d : a < 1) : Summable t := by
  obtain ⟨c,hc,h⟩ := exists_between d
  have hc' := (ge_of_tendsto l (Eventually.of_forall p)).trans hc.le
  apply sparse_sum hk off hc' h
  filter_upwards [l.eventually (gt_mem_nhds hc)] with j hj
  rw [e,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (p _) _)]
  exact pow_le_pow_left₀ (p j) hj.le _

structure Threshold (k : ℕ → ℕ) (t : ℕ → ℝ) (ρ : ℝ) : Prop where
  strict : StrictMono k
  positive : ∀ j, 0 < k j
  off : ∀ n, n ∉ Set.range k → t n = 0
  scale : ∃ u : ℕ → ℝ, (∀ j, 0 < u j) ∧ Tendsto u atTop (𝓝 ρ) ∧
    ∀ j, t (k j) = (u j)⁻¹ ^ k j

theorem Threshold.converges (h : Threshold k t ρ) (hR : 0 ≤ R) (d : R < ρ) :
    Summable (fun n => t n * R ^ n) := by
  obtain ⟨u,p,l,e⟩ := h.scale
  have a := hR.trans_lt d
  refine sparse_geometric (u := fun n => R / u n) h.strict
    (fun n hn => by rw [h.off n hn,zero_mul]) ?_ (fun j => div_nonneg hR (p j).le)
    (tendsto_const_nhds.div l a.ne') ((div_lt_one a).mpr d)
  intro j
  rw [e,div_pow,inv_pow,div_eq_inv_mul]

theorem Threshold.grows (h : Threshold k t ρ) (d : ρ < R) :
    Tendsto (fun j => t (k j) * R ^ k j) atTop atTop := by
  obtain ⟨u,p,l,e⟩ := h.scale
  obtain ⟨b,hb,r⟩ := exists_between d
  have a : 0 < b := (ge_of_tendsto l (Eventually.of_forall fun j => (p j).le)).trans_lt hb
  have w := (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div a).mpr r)).comp h.strict.tendsto_atTop
  apply tendsto_atTop_mono' _ _ w
  filter_upwards [l.eventually (gt_mem_nhds hb)] with j hj
  simp only [Function.comp_apply,e,inv_pow,← div_eq_inv_mul,← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (a.trans r).le a.le)
    (div_le_div_of_nonneg_left (a.trans r).le (p j) hj.le) _

theorem Threshold.exceeds (h : Threshold k t ρ) (d : ρ < R) (C : ℝ) :
    ∃ n, 0 < n ∧ C < t n * R^n := by
  obtain ⟨j,p⟩ := ((h.grows d).eventually (eventually_gt_atTop C)).exists
  exact ⟨_,h.positive j,p⟩

end ANNS.ChapterIII.FiberExpansion.Sharp

