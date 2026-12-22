module

public import ANNS.ChapterIII.BumpRungeInterval

/-! # ANNS III.2.181. Local holomorphic limits with quantitative compact estimates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Runge

open Oka Oka.Transfer Oka.Stein Oka.Grauert
open Set Filter ComplexTangent
open scoped Topology
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W : Opens X} {f : C(U,ℂ)}
variable {x : X} {K L : Set X} {r : ℝ}
open ANNS.ChapterIII.Bumping.Support
open Oka.Grauert.Convexity
variable {D : Set X} {u v w : X → ℂ} {a : Atlas A}
open Metric
variable {F : ℕ → X → ℂ} {k : ℕ}

theorem uniform_limit (l : Coordinates A) (p : ∀ n, Hol A U (F n))
    (e : TendstoUniformlyOn F u atTop (U : Set X)) : Hol A U u := by
  have c (n : ℕ) : ContinuousOn (F n) (U : Set X) :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_hol (p n))
  let t (n : ℕ) : C(U,ℂ) := ⟨fun x => F n x.val,continuous_hol (p n)⟩
  let f : C(U,ℂ) := ⟨fun x => u x.val,continuousOn_iff_continuous_domRestrict.mp
    (e.continuousOn (Frequently.of_forall c))⟩
  have q : Tendsto t atTop (𝓝 f) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
    intro _ _
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε h
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp e ε h] with n a
    exact fun x _ => a _ x.property
  exact (closed l U).mem_of_tendsto q (Eventually.of_forall fun n => p n)

def pointLimit (F : ℕ → X → ℂ) (x : X) : ℂ := limUnder atTop (fun n => F n x)

omit [TopologicalSpace X]

theorem geometric_bound (x : X) (z : 0 ≤ r)
    (h : ∀ n ≥ k, ‖F (n+1) x - F n x‖ ≤ r * (1/2:ℝ)^n) (n : ℕ) :
    dist (F (n+k) x) (pointLimit F x) ≤ r * (1/2:ℝ)^n / (1-1/2) := by
  let g (n : ℕ) := F (n+k) x
  have i (m : ℕ) : dist (g m) (g (m+1)) ≤ r * (1/2:ℝ)^m := by
    rw [dist_comm,dist_eq_norm]
    unfold g
    rw [show m + 1 + k = m + k + 1 by omega]
    exact (h _ (Nat.le_add_left k m)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right m k)) z)
  have c := cauchySeq_of_le_geometric _ _ (by norm_num : (1/2:ℝ) < 1) i
  obtain ⟨s,t⟩ := cauchySeq_tendsto_of_complete c
  have b : pointLimit F x = s :=
    ((tendsto_add_atTop_iff_nat (f := fun n => F n x) k).mp t).limUnder_eq
  rw [b]
  exact dist_le_of_le_geometric_of_tendsto _ _ (by norm_num : (1/2:ℝ) < 1) i t n

theorem uniform_tail (z : 0 ≤ r)
    (h : ∀ n ≥ k, ∀ x ∈ K, ‖F (n+1) x - F n x‖ ≤ r * (1/2:ℝ)^n) :
    TendstoUniformlyOn (fun n => F (n+k)) (pointLimit F) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have t : Tendsto (fun n : ℕ => r * (1/2:ℝ)^n / (1-1/2)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).const_mul r).div_const (1-1/2)
  filter_upwards [t.eventually (gt_mem_nhds he)] with n hn
  intro x hx
  rw [dist_comm]
  exact (geometric_bound x z (fun m hm => h m hm x hx) n).trans_lt hn

end ANNS.ChapterIII.Bumping.Runge

