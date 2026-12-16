module

public import Oka.GrauertPerturbation
public import Mathlib.Analysis.Normed.Operator.Banach

/-! Open mapping and lifting of null sequences for separable complete metrizable
abelian groups with invariant metric. In particular a single norm is not needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Series
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric
variable {E F : Type} [AddCommGroup E] [MetricSpace E] [IsIsometricVAdd E E]
  [AddCommGroup F] [MetricSpace F] [IsIsometricVAdd F F]


theorem dist_sub (x y : E) : dist (x-y) 0 = dist x y := by
  rw [← dist_add_left y,add_comm y,sub_add_cancel,add_zero]

variable [SeparableSpace E] [CompleteSpace F] (f : E →+ F)

omit [IsIsometricVAdd F F] [IsIsometricVAdd E E] in
theorem interior_image (hf : Function.Surjective f) {ε : ℝ} (he : 0 < ε) :
    ∃ x : E, (interior (closure (f '' ball x ε))).Nonempty := by
  obtain ⟨u,hu⟩ := exists_dense_seq E
  have cov : (⋃ n, closure (f '' ball (u n) ε)) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := hf y
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hu x _ he
    exact mem_iUnion.mpr ⟨n,subset_closure ⟨x,hn,rfl⟩⟩
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) cov
  exact ⟨u n,hn⟩

theorem almost_open (hf : Function.Surjective f) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ball (0 : F) δ ⊆ closure (f '' ball 0 ε) := by
  obtain ⟨x,y,hy⟩ := interior_image f hf (half_pos he)
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  obtain ⟨_,⟨b,hb,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (interior_subset hy) _ (half_pos hd)
  refine ⟨d/2,half_pos hd,?_⟩
  intro z hz
  have hh : f b + z ∈ closure (f '' ball x (ε/2)) := by
    apply hs
    apply (dist_triangle _ (f b) _).trans_lt
    rw [show dist (f b + z) (f b) = dist z 0 by
          simpa only [add_zero] using dist_add_left (f b) z 0,dist_comm (f b)]
    exact (add_lt_add (show dist z 0 < d/2 from hz) e).trans_eq (add_halves _)
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨_,⟨a,ha,rfl⟩,ea⟩ := Metric.mem_closure_iff.mp hh r hr
  refine ⟨_,⟨a-b,?_,rfl⟩,?_⟩
  · rw [mem_ball,dist_sub]
    exact (dist_triangle _ x _).trans_lt ((add_lt_add (mem_ball.mp ha)
      (by rw [dist_comm]; exact mem_ball.mp hb)).trans_eq (add_halves _))
  · rw [map_sub,← dist_add_left (f b),add_comm (f b) (_ - _),sub_add_cancel]
    exact ea

variable [CompleteSpace E]

theorem open_zero (hf : Function.Surjective f) (hc : Continuous f) {ε : ℝ} (he : 0 < ε) :
    f '' ball 0 ε ∈ 𝓝 (0 : F) := by
  let a (n : ℕ) := ε / 4 * (1 / 2 : ℝ)^n
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  choose d hd hs using fun n => almost_open f hf (ha n)
  let r (n : ℕ) := min (d n) (a n)
  have hr (n : ℕ) : 0 < r n := lt_min (hd n) (ha n)
  apply Metric.mem_nhds_iff.mpr
  refine ⟨r 0,hr 0,?_⟩
  intro y hy
  let P (n : ℕ) := {x : E // dist y (f x) < r n}
  have next (n : ℕ) (x : P n) : ∃ z : P (n+1), dist x.val z.val ≤ a n := by
    have h : y - f x ∈ ball (0 : F) (d n) := by
      rw [mem_ball,dist_sub]
      exact x.property.trans_le (min_le_left _ _)
    obtain ⟨_,⟨b,hb,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (hs n h) _ (hr (n+1))
    refine ⟨⟨x.val+b,?_⟩,?_⟩
    · rw [map_add]
      rw [← dist_add_left (f x.val),add_comm (f x.val) (_ - _),sub_add_cancel] at e
      exact e
    · change dist x.val (x.val+b) ≤ a n
      rw [dist_comm]
      simpa only [add_zero,dist_add_left] using
        (show dist (x.val+b) (x.val+0) ≤ a n by rw [dist_add_left]; exact (mem_ball.mp hb).le)
  let w : (n : ℕ) → P n := Nat.rec ⟨0,by rw [map_zero]; exact hy⟩
    (fun n x => (next n x).choose)
  let u (n : ℕ) := (w n).val
  have step (n : ℕ) : dist (u n) (u (n+1)) ≤ a n := (next n (w n)).choose_spec
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) (ε/4) (by norm_num) step)
  refine ⟨x,?_,?_⟩
  · have h := dist_le_of_le_geometric_of_tendsto (1/2) (ε/4) (by norm_num) step hx 0
    change dist 0 x ≤ _ at h
    rw [mem_ball,dist_comm]
    norm_num at h
    linarith
  · have hl : Tendsto a atTop (𝓝 0) := by
      simpa [a] using (tendsto_const_nhds (x := ε/4)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    apply tendsto_nhds_unique ((hc.tendsto x).comp hx)
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) _ hl
    intro n
    rw [dist_comm]
    exact (w n).property.le.trans (min_le_right _ _)

/-- Choose a whole sequence of preimages tending to zero. -/
theorem lift_null (hf : Function.Surjective f) (hc : Continuous f)
    {y : ℕ → F} (hy : Tendsto y atTop (𝓝 0)) :
    ∃ x : ℕ → E, Tendsto x atTop (𝓝 0) ∧ ∀ n, f (x n) = y n := by
  let a (k : ℕ) := (1/2 : ℝ)^k
  have ha : Tendsto a atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let P (n k : ℕ) := y n ∈ f '' ball 0 (a k)
  have hp (k : ℕ) : ∀ᶠ n in atTop, P n k := hy (open_zero f hf hc (ε := a k) (by unfold a; positivity))
  let m (n : ℕ) := Nat.findGreatest (P n) n
  have get (n : ℕ) : ∃ t, f t = y n ∧ (P n 0 → dist t 0 < a (m n)) := by
    by_cases e : P n 0
    · obtain ⟨t,ht,h⟩ := (show P n (m n) from Nat.findGreatest_spec (Nat.zero_le _) e)
      exact ⟨t,h,fun _ => ht⟩
    · obtain ⟨t,ht⟩ := hf (y n)
      exact ⟨t,ht,fun he => (e he).elim⟩
  choose x hx hb using get
  refine ⟨x,Metric.tendsto_nhds.mpr ?_,hx⟩
  intro ε he
  obtain ⟨k,hk⟩ := eventually_atTop.1 (ha.eventually (gt_mem_nhds he))
  filter_upwards [hp 0,hp k,eventually_ge_atTop k] with n h₀ h₁ h₂
  exact (hb n h₀).trans (hk _ (Nat.le_findGreatest h₂ h₁))

end Oka.Grauert.Series
