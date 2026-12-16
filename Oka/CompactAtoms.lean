module

public import Oka.CutGrowth

/-! Encode a compact set by a null sequence. The indices used for each point are distinct and the same geometric coefficients work for all points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric
variable {E : Type} [AddCommGroup E] [Module ℝ E] [MetricSpace E]
variable [ContinuousSMul ℝ E]


omit [ContinuousSMul ℝ E] [Module ℝ E] in
theorem enumerate {I : Type} (a : ℕ → I → E) (hf : ∀ n, (range (a n)).Finite)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ x, dist (a n x) 0 < ε) :
    ∃ t : ℕ → E, Tendsto t atTop (𝓝 0) ∧
      ∀ x, ∃ e : ℕ → ℕ, Function.Injective e ∧ ∀ n, t (e n) = a n x := by
  let J := Σ n, ↥(range (a n))
  let _ : ∀ n, Finite (range (a n)) := fun n => (hf n).to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat J
  let v : J → E := fun i => i.2.val
  let t := Function.extend f v (fun _ => (0:E))
  refine ⟨t,Metric.tendsto_nhds.mpr ?_,fun x => ⟨fun n => f ⟨n,⟨a n x,x,rfl⟩⟩,
    fun m n eq => congrArg Sigma.fst (hf eq),fun n => hf.extend_apply v _ _⟩⟩
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h ε he)
  let s (n : ℕ) := range (fun z : range (a n) => f ⟨n,z⟩)
  have hs := (finite_Iio N).biUnion (t := s) (fun n _ => finite_range _)
  rw [← Nat.cofinite_eq_atTop]
  filter_upwards [show (⋃ n ∈ Iio N, s n)ᶜ ∈ cofinite from
    mem_cofinite.mpr (by rw [compl_compl]; exact hs)] with j hj
  by_cases h : j ∈ range f
  · obtain ⟨⟨n,⟨_,x,rfl⟩⟩,rfl⟩ := h
    have hn : N ≤ n := le_of_not_gt fun h =>
      hj (mem_iUnion₂.mpr ⟨n,h,mem_range_self _⟩)
    unfold t
    rw [hf.extend_apply]
    exact hN n hn x
  · unfold t
    rw [Function.extend_apply' _ _ _ h,dist_self]
    exact he

theorem net {K : Set E} (h : IsCompact K) (n : ℕ) :
    ∃ a : K → E, (range a).Finite ∧ ∀ x : K, dist (a x) x.val < 1 / ((n:ℝ)+1) ∧
      dist ((2:ℝ)^n • a x) ((2:ℝ)^n • x.val) < 1 / ((n:ℝ)+1) ∧
      dist ((2:ℝ)^(n+1) • a x) ((2:ℝ)^(n+1) • x.val) < 1 / ((n:ℝ)+1) := by
  let ε := 1 / ((n:ℝ)+1)
  let U (x : E) := {y : E | dist x y < ε ∧
    dist ((2:ℝ)^n • x) ((2:ℝ)^n • y) < ε ∧ dist ((2:ℝ)^(n+1) • x) ((2:ℝ)^(n+1) • y) < ε}
  have ho (x : E) : IsOpen (U x) :=
    by
      have o (z : E) (f : E → E) (hf : Continuous f) : IsOpen {y | dist z (f y) < ε} :=
        isOpen_lt (continuous_const.dist hf) continuous_const
      exact (o x id continuous_id).inter
        ((o _ (fun y => (2:ℝ)^n • y) (by fun_prop)).inter
          (o _ (fun y => (2:ℝ)^(n+1) • y) (by fun_prop)))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨s,hs⟩ := h.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,by simp [U,he]⟩)
  choose a ha hh using fun x : K => mem_iUnion₂.mp (hs x.property)
  exact ⟨a,s.finite_toSet.subset (by rintro _ ⟨x,rfl⟩; exact ha x),hh⟩

variable [IsIsometricVAdd E E]

theorem atoms {K : Set E} (h : IsCompact K) :
    ∃ t : ℕ → E, Tendsto t atTop (𝓝 0) ∧ ∀ x ∈ K, ∃ e : ℕ → ℕ, Function.Injective e ∧
      Tendsto (fun N => ∑ j ∈ Finset.range N, ((1/2:ℝ)^j) • t (e j)) atTop (𝓝 x) := by
  choose a ha hh using net h
  let g : ℕ → K → E
    | 0 => fun _ => 0
    | n+1 => a n
  have hg (n : ℕ) : (range (g n)).Finite := by
    cases n with
    | zero => exact (finite_singleton (0:E)).subset (by rintro _ ⟨_,rfl⟩; rfl)
    | succ n => exact ha n
  let b (n : ℕ) (x : K) := (2:ℝ)^n • (g (n+1) x - g n x)
  have hb (n : ℕ) : (range (b n)).Finite := by
    apply (((hg (n+1)).prod (hg n)).image
      (fun z : E × E => (2:ℝ)^n • (z.1-z.2))).subset
    rintro _ ⟨x,rfl⟩
    exact ⟨(g (n+1) x,g n x),⟨mem_range_self x,mem_range_self x⟩,rfl⟩
  have hl : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in atTop, ∀ x, dist (b n x) 0 < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hl.eventually (gt_mem_nhds (half_pos he)))
    filter_upwards [eventually_ge_atTop (N+1)] with n hn x
    obtain _|n := n
    · omega
    unfold b
    rw [smul_sub,Series.dist_sub]
    exact (dist_triangle _ ((2:ℝ)^(n+1) • x.val) _).trans_lt
      ((add_lt_add ((hh (n+1) x).2.1.trans (hN _ (by omega)))
        (by rw [dist_comm]; exact (hh n x).2.2.trans (hN _ (by omega)))).trans_eq (add_halves _))
  obtain ⟨t,ht,e⟩ := enumerate b hb hu
  refine ⟨t,ht,?_⟩
  intro x hx
  obtain ⟨j,hj,h'⟩ := e ⟨x,hx⟩
  refine ⟨j,hj,?_⟩
  have id (n : ℕ) : (1/2:ℝ)^n • t (j n) = g (n+1) ⟨x,hx⟩ - g n ⟨x,hx⟩ := by
    rw [h',show b n _ = _ from rfl,smul_smul,← mul_pow]
    norm_num
  simp only [id,Finset.sum_range_sub (fun n => g n ⟨x,hx⟩)]
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [g,sub_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hl.eventually (gt_mem_nhds he)] with n hn
  exact ((hh n ⟨x,hx⟩).1).trans hn

end Oka.Grauert.Cut
