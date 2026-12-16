module

public import Oka.GrauertOpenMapping

/-! Subexponential arrays and simultaneous lifts of all rows through an open surjection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric
variable {H E F : Type} [AddCommGroup E] [AddCommGroup F]
variable [Module ℝ E] [Module ℝ F]


abbrev Grid := ℕ × ℕ

theorem cofinal {α β : Type} {f : α → β} (hf : Function.Injective f) :
    Tendsto f cofinite cofinite :=
  tendsto_def.mpr (fun _ h => mem_cofinite.mpr ((mem_cofinite.mp h).preimage hf.injOn))

theorem pair_top : Tendsto Nat.pairEquiv cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  exact cofinal Nat.pairEquiv.injective

theorem unpair_top : Tendsto Nat.pairEquiv.symm atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact cofinal Nat.pairEquiv.symm.injective

theorem row_top (i : ℕ) : Tendsto (fun k : ℕ => (i,k)) atTop cofinite := by
  rw [← Nat.cofinite_eq_atTop]
  exact cofinal (fun _ _ e => congrArg Prod.snd e)

theorem diagonal {α : Type} {l : Filter α} {u : α → ℕ} (hu : Tendsto u l atTop)
    [MetricSpace H] [Zero H] (f : ℕ → α → H) (h : ∀ n, Tendsto (f n) l (𝓝 0)) :
    ∃ k : α → ℕ, Tendsto k l atTop ∧ Tendsto (fun i => f (k i) i) l (𝓝 0) := by
  let P (i : α) (n : ℕ) := dist (f n i) 0 < 1 / ((n:ℝ)+1)
  have hp (n : ℕ) : ∀ᶠ i in l, P i n := Metric.tendsto_nhds.mp (h n) _ (by positivity)
  let k (i : α) := Nat.findGreatest (P i) (u i)
  have hk : Tendsto k l atTop := by
    apply Filter.tendsto_atTop.mpr
    intro n
    filter_upwards [hu.eventually (eventually_ge_atTop n),hp n] with i hi he
    exact Nat.le_findGreatest hi he
  refine ⟨k,hk,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hp 0,(ht.comp hk).eventually (gt_mem_nhds he)] with i hi hi'
  exact lt_trans (show P i (k i) from Nat.findGreatest_spec (Nat.zero_le _) hi) hi'

variable [MetricSpace E] [MetricSpace F]

/-- The row index and the Taylor degree go to infinity jointly, i.e. off
finite subsets. Each individual row may have infinitely many coefficients. -/
def Growth (x : Grid → E) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Tendsto (fun p => (r ^ p.2) • x p) cofinite (𝓝 0)

def slow (n : ℕ) : ℝ := 1 - 1 / ((n:ℝ)+1+1)

theorem slow_pos (n : ℕ) : 0 < slow n := by
  apply sub_pos.mpr
  rw [div_lt_iff₀ (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem slow_lt (n : ℕ) : slow n < 1 := sub_lt_self _ (by positivity)

theorem slow_limit : Tendsto slow atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  unfold slow
  simpa [Function.comp_def] using
    (tendsto_const_nhds (x := (1:ℝ))).sub (ht.comp (tendsto_add_atTop_nat 1))

theorem Growth.normalize {x : Grid → E} (h : Growth x) :
    ∃ d : Grid → ℝ, (∀ p, 0 < d p) ∧ Tendsto d cofinite (𝓝 1) ∧
      Tendsto (fun p => (d p ^ p.2) • x p) cofinite (𝓝 0) := by
  obtain ⟨k,hk,hx⟩ := diagonal pair_top (fun n p => slow n ^ p.2 • x p)
    (fun n => h _ (slow_pos n) (slow_lt n))
  exact ⟨fun p => slow (k p),fun p => slow_pos _,slow_limit.comp hk,hx⟩

variable [ContinuousSMul ℝ E]

theorem bounded_smul {α : Type} {l : Filter α} {x : α → E} {c : α → ℝ}
    (h : Tendsto x l (𝓝 0)) (e : ∀ᶠ i in l, c i ∈ Icc (0:ℝ) 1) :
    Tendsto (fun i => c i • x i) l (𝓝 0) := by
  apply _root_.tendsto_nhds.mpr
  intro U ho hz
  obtain ⟨V,W,_,hw,hv,hw',hs⟩ := generalized_tube_lemma (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (isCompact_singleton (x := (0:E))) (ho.preimage
      (show Continuous (fun p : ℝ × E => p.1 • p.2) from continuous_fst.smul continuous_snd))
    (by rintro ⟨a,_⟩ ⟨_,rfl⟩; simpa using hz)
  filter_upwards [h (hw.mem_nhds (hw' (mem_singleton _))),e] with i hi hc
  exact hs (show (c i,x i) ∈ V ×ˢ W from ⟨hv hc,hi⟩)

theorem inflate {d : Grid → ℝ} (hd : ∀ p, 0 < d p) (hl : Tendsto d cofinite (𝓝 1))
    {x : Grid → E} (hx : Tendsto x cofinite (𝓝 0)) :
    Growth (fun p => ((d p ^ p.2)⁻¹) • x p) := by
  intro r hr hr'
  simp only [smul_smul,← div_eq_mul_inv,← div_pow]
  apply bounded_smul hx
  filter_upwards [hl.eventually (lt_mem_nhds hr')] with p hp
  exact ⟨pow_nonneg (div_pos hr (hd p)).le _,
    pow_le_one₀ (div_pos hr (hd p)).le ((div_le_one (hd p)).mpr hp.le)⟩

variable [IsIsometricVAdd E E] [IsIsometricVAdd F F]
variable [CompleteSpace E] [CompleteSpace F] [SeparableSpace E]

theorem lift (f : E →ₗ[ℝ] F) (onto : Function.Surjective f) (hc : Continuous f)
    {y : Grid → F} (hy : Growth y) :
    ∃ x : Grid → E, Growth x ∧ ∀ p, f (x p) = y p := by
  obtain ⟨d,hd,hl,ht⟩ := hy.normalize
  obtain ⟨z,hz,e⟩ := Series.lift_null f.toAddMonoidHom onto hc (ht.comp unpair_top)
  refine ⟨_,inflate hd hl (hz.comp pair_top),?_⟩
  intro p
  have h : f (z (Nat.pairEquiv p)) = (d p ^ p.2) • y p := by
    simpa only [LinearMap.toAddMonoidHom_coe,Function.comp_apply,Equiv.symm_apply_apply] using e (Nat.pairEquiv p)
  simp only [Function.comp_apply,map_smul,h,inv_smul_smul₀ (pow_pos (hd p) _).ne']

end Oka.Grauert.Cut
