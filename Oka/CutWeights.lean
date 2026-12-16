module

public import Oka.CutSubspace
public import Oka.CutReach

/-! Normal weights for a power series on the locus |s| < 1. The limit to one is allowed to depend on both indices. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer Summation
variable {Y : Type} [TopologicalSpace Y] {A : Functions Y} {sm : Montel.Smooth A}
variable {U V W T : Opens Y} {p : Y} {I J : Type}



open Montel

abbrev normGauge (sm : Smooth A) (V : Opens Y) := gauge (sm V).some

def UnitBound (A : Functions Y) (s : Coeff A.R V) := ∀ x : V, ‖A.ev x s‖ < 1

theorem UnitBound.res {s : Coeff A.R V} (h : UnitBound A s) (k : W ≤ V) :
    UnitBound A (ρ A.R k s) := fun x => by rw [A.res]; exact h _

theorem scalar_le (sm : Smooth A) (V : Opens Y)
    (K : (normGauge sm V).ι) (r : ℝ) (hr : 0 ≤ r) :
    ‖(normGauge sm V).j (scalarHom sm V r) K‖ ≤ r := by
  change Compacts V at K
  change ‖samples A V (Compact.scalar sm V r) K‖ ≤ r
  apply (ContinuousMap.norm_le _ hr).mpr
  intro x
  change ‖A.ev x.val _‖ ≤ r
  rw [Compact.ev_scalar,Complex.norm_real,Real.norm_of_nonneg hr]

theorem UnitBound.compact {s : Coeff A.R V} (h : UnitBound A s) (K : Compacts V) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x : K, ‖A.ev x.val s‖ ≤ r := by
  by_cases e : (K : Set V).Nonempty
  · obtain ⟨x,_,hx⟩ := K.isCompact.exists_isMaxOn e (A.cont s).norm.continuousOn
    exact ⟨_,norm_nonneg _,h x,fun y => hx y.property⟩
  exact ⟨0,le_rfl,zero_lt_one,fun y => (e ⟨_,y.property⟩).elim⟩

def weights (sm : Smooth A) (s : Coeff A.R V) (d : Grid → ℝ) (p : Grid) : Coeff A.R V :=
  Compact.scalar sm V ((d p ^ p.2)⁻¹) * s ^ p.2

theorem UnitBound.geometric {s : Coeff A.R V} (h : UnitBound A s) (sm : Smooth A)
    {d : Grid → ℝ} (hd : ∀ p, 0 < d p) (hl : Tendsto d cofinite (𝓝 1)) :
    Geometric (normGauge sm V) (weights sm s d) := by
  intro K
  change Compacts V at K
  obtain ⟨r,hr,hr',e⟩ := h.compact K
  obtain ⟨q,hq,hq'⟩ := exists_between hr'
  have hq₀ : 0 < q := hr.trans_lt hq
  refine ⟨q,hq₀.le,hq',?_⟩
  have he : Tendsto (fun p => r / d p) cofinite (𝓝 r) := by
    simpa using! (tendsto_const_nhds (x := r)).div hl one_ne_zero
  filter_upwards [he.eventually (gt_mem_nhds hq)] with p hp
  change ‖samples A V (weights sm s d p) K‖ ≤ _
  apply (ContinuousMap.norm_le _ (pow_nonneg hq₀.le _)).mpr
  intro x
  change ‖A.ev x.val _‖ ≤ _
  unfold weights
  rw [map_mul,Compact.ev_scalar,map_pow,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by exact (inv_pos.mpr (pow_pos (hd p) _)).le),norm_pow,mul_comm,
    ← div_eq_mul_inv,← div_pow]
  exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (hd p).le)
    ((div_le_div_of_nonneg_right (e x) (hd p).le).trans hp.le) _

def Inside (k : W ≤ V) (K : Compacts V) := ∀ x : W, (⟨x.val,k x.property⟩ : V) ∈ K

theorem norm_restrict (k : W ≤ V) {K : Compacts V} (h : Inside k K)
    (a : Coeff A.R V) (L : Compacts W) :
    ‖samples A W (ρ A.R k a) L‖ ≤ ‖samples A V a K‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
  intro x
  change ‖A.ev x.val _‖ ≤ _
  rw [A.res]
  exact ContinuousMap.norm_coe_le_norm (samples A V a K) ⟨_,h x.val⟩

variable {K : Compacts V}

def toSmall (k : W ≤ V) (h : Inside k K)
    (m : (normGauge sm V).Space) : (normGauge sm W).Space :=
  (normGauge sm W).make (fun n => ρ A.R k ((normGauge sm V).coeff n m))
    (fun L => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_restrict _ h _ L) ((normGauge sm V).total m K).summable)

theorem toSmall_le (k : W ≤ V) (h : Inside k K) (m : (normGauge sm V).Space)
    (L : (normGauge sm W).ι) : ‖(toSmall k h m).val L‖ ≤ ‖m.val K‖ := by
  apply hasSum_le _ ((normGauge sm W).total _ L) ((normGauge sm V).total m K)
  intro j
  simp only [toSmall,Gauge.coeff_make]
  exact norm_restrict _ h _ _

theorem Small.cutoff {m : ℕ → (normGauge sm V).Space} (h : Small atTop m) (K : Compacts V) :
    ∃ (N : ℕ) (c : ℝ), 0 ≤ c ∧ (∀ n, ‖(m n).val K‖ ≤ c) ∧
      ∀ n ≥ N, ‖(m n).val K‖ ≤ 1/2 := by
  obtain ⟨c,hc⟩ := (h K).bddAbove_range
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h K).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  exact ⟨N,max c 0,le_max_right _ _,fun n => (hc (mem_range_self _)).trans (le_max_left _ _),
    fun n hn => (hN n hn).le⟩

end Oka.Grauert.Cut
