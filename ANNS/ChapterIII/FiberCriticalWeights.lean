module

public import ANNS.ChapterIII.FiberSparseSeries

/-! # ANNS III.2.207–208. The square-root and inverse-radius weights and the growth of forced coefficients -/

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

def entireWeights (k : ℕ → ℕ) (d : ℕ → ℝ) := sparse k (fun n => Real.sqrt (d n))
def discWeights (k : ℕ → ℕ) (R : ℝ) := sparse k (fun n => R⁻¹ ^ n)
def forced (d t : ℕ → ℝ) (n : ℕ) := |t n| / d n

theorem sqrt_root (h : Rate.Data d) (hn : 0 < n) :
    Real.sqrt (Rate.root d n) ^ n = Real.sqrt (d n) := by
  rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) n),pow_right_comm,
    Real.sq_sqrt (h.root_pos _ hn).le,h.root_pow hn]

variable (h : Rate.Data d) (hk : StrictMono k) (hp : ∀ j, 0 < k j)

include h hk hp

theorem entire_sum (e : Tendsto (Rate.root d ∘ k) atTop (𝓝 0)) (hR : 0 ≤ R) :
    Summable (fun n => |entireWeights k d n| * R ^ n) := by
  refine sparse_geometric (u := fun j => Real.sqrt (Rate.root d (k j)) * R) hk ?_ ?_
    (fun j => mul_nonneg (Real.sqrt_nonneg _) hR) ?_ (show (0:ℝ) < 1 from zero_lt_one)
  · intro n hn
    rw [entireWeights,sparse_off hn,abs_zero,zero_mul]
  · intro j
    rw [entireWeights,sparse_at,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,sqrt_root h (hp j)]
  simpa only [Real.sqrt_zero,zero_mul,Function.comp_apply] using e.sqrt.mul_const R

theorem entire_threshold (e : Tendsto (Rate.root d ∘ k) atTop (𝓝 0)) :
    Threshold k (forced d (entireWeights k d)) 0 := by
  refine ⟨hk,hp,fun n hn => ?_,fun j => Real.sqrt (Rate.root d (k j)),
    fun j => Real.sqrt_pos.mpr (h.root_pos _ (hp j)),?_,?_⟩
  · rw [forced,entireWeights,sparse_off hn,abs_zero,zero_div]
  · simpa only [Real.sqrt_zero,Function.comp_apply] using e.sqrt
  intro j
  rw [forced,entireWeights,sparse_at,abs_of_nonneg (Real.sqrt_nonneg _),inv_pow,sqrt_root h (hp j)]
  have hd := h.pos _ (hp j)
  have p := Real.sqrt_pos.mpr hd
  exact (div_eq_iff hd.ne').mpr (by
    conv_rhs => rhs; rw [← Real.sq_sqrt hd.le]
    rw [sq,inv_mul_cancel_left₀ p.ne'])

theorem disc_threshold (hR : 0 < R) (e : Tendsto (Rate.root d ∘ k) atTop (𝓝 ρ)) :
    Threshold k (forced d (discWeights k R)) (ρ * R) := by
  refine ⟨hk,hp,fun n hn => ?_,fun j => Rate.root d (k j) * R,
    fun j => mul_pos (h.root_pos _ (hp j)) hR,e.mul_const R,?_⟩
  · rw [forced,discWeights,sparse_off hn,abs_zero,zero_div]
  intro j
  rw [forced,discWeights,sparse_at,abs_of_nonneg (by positivity),inv_pow,inv_pow,
    mul_pow,h.root_pow (hp j),div_eq_mul_inv,mul_inv_rev]

omit h in
theorem disc_sum (hR : 0 < R) (hs : 0 ≤ ρ) (e : ρ < R) :
    Summable (fun n => |discWeights k R n| * ρ ^ n) := by
  have q : Threshold k (fun n => |discWeights k R n|) R := by
    refine ⟨hk,hp,fun n hn => ?_,fun _ => R,fun _ => hR,tendsto_const_nhds,?_⟩
    · rw [discWeights,sparse_off hn,abs_zero]
    intro j
    rw [discWeights,sparse_at,abs_of_nonneg (by positivity)]
  exact q.converges hs e

end ANNS.ChapterIII.FiberExpansion.Sharp
