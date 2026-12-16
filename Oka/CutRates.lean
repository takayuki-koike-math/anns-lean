module

public import Oka.CutMontel

/-! A compact-open description of subexponential growth. The constants on each closed subdisc must tend to zero along the family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Montel Summation
variable {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] {A : Functions X} {U L : Opens X}
variable (sm : Smooth A)



theorem row_bound {f : Grid → ℝ} (h : ∀ p, 0 ≤ f p) (hf : Tendsto f cofinite (𝓝 0)) :
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ Tendsto C atTop (𝓝 0) ∧ ∀ p, f p ≤ C p.1 := by
  let C (i : ℕ) := ⨆ n : ℕ, f (i,n)
  have e (i n : ℕ) : f (i,n) ≤ C i :=
    le_ciSup (f := fun j => f (i,j)) (hf.comp (row_top i)).bddAbove_range n
  have c (i : ℕ) : 0 ≤ C i := (h _).trans (e i 0)
  refine ⟨C,c,tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (c i),?_⟩,
    fun p => e _ _⟩
  intro b hb
  have fin := eventually_cofinite.mp (hf.eventually_lt_const (half_pos hb))
  obtain ⟨N,hN⟩ := (fin.image Prod.fst).bddAbove
  filter_upwards [eventually_gt_atTop N] with i hi
  apply lt_of_le_of_lt _ (half_lt_self hb)
  exact ciSup_le fun n => le_of_not_gt fun hn =>
    (not_le_of_gt hi) (hN ⟨(i,n),hn.not_gt,rfl⟩)

theorem grid_geometric {C : ℕ → ℝ} (hc : ∀ i, 0 ≤ C i) (ht : Tendsto C atTop (𝓝 0))
    {q : ℝ} (hq : 0 ≤ q) (hl : q < 1) :
    Tendsto (fun p : Grid => q ^ p.2 * C p.1) cofinite (𝓝 0) := by
  have hp (p : Grid) : 0 ≤ q ^ p.2 * C p.1 := mul_nonneg (pow_nonneg hq _) (hc _)
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun p => ha.trans_le (hp p),?_⟩
  intro b hb
  obtain ⟨c,he⟩ := ht.bddAbove_range
  have h : Tendsto (fun n : ℕ => q^n*c) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hl).mul_const c
  obtain ⟨m,hm⟩ := eventually_atTop.mp (ht.eventually_lt_const hb)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.eventually_lt_const hb)
  apply eventually_cofinite.mpr
  apply ((finite_Iio m).prod (finite_Iio n)).subset
  rintro ⟨i,j⟩ hp'
  change ¬ q ^ j * C i < b at hp'
  exact ⟨lt_of_not_ge fun h' => hp' ((mul_le_of_le_one_left (hc _) (pow_le_one₀ hq hl.le)).trans_lt
      (hm _ h')),lt_of_not_ge fun h' => hp' ((mul_le_mul_of_nonneg_left
        (he (mem_range_self i)) (pow_nonneg hq j)).trans_lt (hn j h'))⟩

def Rates (A : Functions X) {U : Opens X} (x : Grid → Coeff A.R U) : Prop :=
  ∀ (K : Compacts U) (r : ℝ), 0 < r → r < 1 →
    ∃ C : ℕ → ℝ, (∀ i, 0 ≤ C i) ∧ Tendsto C atTop (𝓝 0) ∧
      ∀ (i n : ℕ) (z : K), r^n * ‖A.ev z.val (x (i,n))‖ ≤ C i

theorem hol_rapid (x : Grid → Coeff A.R U) : (hol sm U).rapid x ↔ Rates A x := by
  let _ := (hol sm U).real
  let _ := (hol sm U).metric
  have eq (r : ℝ) (hr : 0 < r) (K : Compacts U) (p : Grid) :
      ‖samples A U ((r^p.2) • x p) K‖ = r^p.2 * ‖samples A U (x p) K‖ := by
    rw [hol_real sm,samples_real,norm_smul,Real.norm_of_nonneg (pow_nonneg hr.le _)]
  constructor
  · intro h K r hr hl
    have he := (hol_emb sm U).isInducing.tendsto_nhds_iff.mp (h r hr hl)
    rw [map_zero] at he
    have hm : Tendsto (fun p => r^p.2 * ‖samples A U (x p) K‖) cofinite (𝓝 0) := by
      simpa only [Function.comp_def,Pi.zero_apply,norm_zero,eq r hr] using
        (tendsto_pi_nhds.mp he K).norm
    obtain ⟨C,hc,ht,hb⟩ := row_bound (fun p => mul_nonneg (pow_nonneg hr.le _) (norm_nonneg _)) hm
    exact ⟨C,hc,ht,fun i n z => (mul_le_mul_of_nonneg_left
      (ContinuousMap.norm_coe_le_norm (samples A U (x (i,n)) K) z)
        (pow_nonneg hr.le _)).trans (hb (i,n))⟩
  · intro h r hr hl
    rw [(hol_emb sm U).isInducing.tendsto_nhds_iff,map_zero]
    apply tendsto_pi_nhds.mpr
    intro K
    obtain ⟨s,hs,hs'⟩ := exists_between hl
    have sp := hr.trans hs
    obtain ⟨C,hc,ht,hb⟩ := h K s sp hs'
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _
      (grid_geometric hc ht (div_pos hr sp).le ((div_lt_one sp).mpr hs))
    intro p
    rw [Function.comp_apply,eq r hr]
    have hle : s^p.2 * ‖samples A U (x p) K‖ ≤ C p.1 := by
      rw [mul_comm,← le_div_iff₀ (pow_pos sp _)]
      exact (ContinuousMap.norm_le _ (div_nonneg (hc _) (pow_nonneg sp.le _))).mpr fun z =>
        (le_div_iff₀ (pow_pos sp _)).mpr ((mul_comm _ _).trans_le (hb _ _ z))
    apply le_trans _ (mul_le_mul_of_nonneg_left hle (pow_nonneg (div_pos hr sp).le _))
    rw [← mul_assoc,div_pow,div_mul_cancel₀ _ (pow_pos sp _).ne']

end Oka.Grauert.Cut
