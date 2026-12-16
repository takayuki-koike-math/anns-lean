module

public import Oka.CutGrowth
public import Oka.GrauertNuclear

/-! Propagation of compact-open ℓ¹ estimates through one parameter expansion. Each seminorm may have its own geometric ratio. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Classical
namespace Oka.Grauert.Cut
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Summation
variable {R : Type} [Ring R] {S : Gauge R}
variable {H : Type} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
variable [Module R H] [ContinuousConstSMul R H] {D : Probes H} {t : ℕ → H}


def Small {I : Type} (l : Filter I) (m : I → S.Space) : Prop :=
  ∀ i, Tendsto (fun p => ‖(m p).val i‖) l (𝓝 0)

def Geometric (S : Gauge R) (a : Grid → R) : Prop :=
  ∀ i, ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧
    ∀ᶠ p in cofinite, ‖S.j (a p) i‖ ≤ q ^ p.2

theorem rows {P : Grid → Prop} (h : ∀ᶠ p in cofinite, P p) :
    ∀ᶠ n in atTop, ∀ k, P (n,k) := by
  have hf : {p | P p}ᶜ.Finite := mem_cofinite.mp h
  rw [← Nat.cofinite_eq_atTop]
  apply mem_cofinite.mpr
  apply (hf.image Prod.fst).subset
  intro n hn
  obtain ⟨k,hk⟩ := not_forall.mp hn
  exact ⟨(n,k),hk,rfl⟩

variable {m : Grid → S.Space} {a : Grid → R} {v : ℕ → S.Space}

theorem Small.control (h : Small atTop v) :
    Bounded S.probes (Gauge.weight v) S := by
  intro i
  obtain ⟨c,hc⟩ := (h i).bddAbove_range
  exact ⟨i,max c 0,le_max_right _ _,fun n u => (S.times_bound u _ i).trans
    (mul_le_mul_of_nonneg_left ((hc (mem_range_self n)).trans (le_max_left _ _)) (norm_nonneg _))⟩

theorem Geometric.normal (h : Geometric S a) (n : ℕ) : S.Normal (fun k => a (n,k)) := by
  intro i
  obtain ⟨q,hq,hl,hh⟩ := h i
  apply Summable.of_norm_bounded_eventually_nat (summable_geometric_of_lt_one hq hl)
  filter_upwards [(row_top n).eventually hh] with k hk
  simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hk

theorem Small.row (h : Small cofinite m) (n : ℕ) : Small atTop (fun k => m (n,k)) :=
  fun i => (h i).comp (row_top n)

def combine (h : Small cofinite m) (u : Geometric S a) (n : ℕ) : S.Space :=
  (h.row n).control.sum (S.make _ (u.normal n))

theorem combined (h : Small cofinite m) (u : Geometric S a) (n : ℕ) :
    HasSum (fun k => S.times (a (n,k)) (m (n,k))) (combine h u n) := by
  have he := (h.row n).control.computes (S.make _ (u.normal n))
  simp only [Gauge.coeff_make] at he
  exact he

theorem small_combine (h : Small cofinite m) (u : Geometric S a) :
    Small atTop (combine h u) := by
  intro i
  obtain ⟨q,hq,hl,hh⟩ := u i
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let b := ε/2 * (1-q)
  have hb : 0 < b := mul_pos (half_pos he) (sub_pos.mpr hl)
  filter_upwards [rows hh,rows ((h i).eventually (gt_mem_nhds hb))] with n hn hn'
  let f : S.Space →+ S.Entry i := (Pi.evalAddMonoidHom _ i).comp S.rows.subtype
  have hf : Continuous f := (continuous_apply i).comp continuous_subtypeVal
  have e := (combined h u n).map f hf
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt (e.norm_le_of_bounded
    ((hasSum_geometric_of_lt_one hq hl).mul_right b) ?_) ?_
  · intro k
    exact (S.times_bound (a (n,k)) (m (n,k)) i).trans
      (mul_le_mul (hn k) (hn' k).le (norm_nonneg _) (pow_nonneg hq _))
  · rw [show b = ε/2 * (1-q) from rfl, mul_comm (ε/2),← mul_assoc,inv_mul_cancel₀
        (sub_pos.mpr hl).ne',one_mul]
    exact half_lt_self he

theorem eval_combine (v : Bounded D (Gauge.mult t) S)
    (h : Small cofinite m) (u : Geometric S a) (n : ℕ) :
    HasSum (fun k => a (n,k) • v.sum (m (n,k))) (v.sum (combine h u n)) := by
  convert (combined h u n).map v.sum v.continuous using 1
  funext k
  exact (Gauge.sum_times v _ _).symm

end Oka.Grauert.Cut
