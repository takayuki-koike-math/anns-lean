module

public import Oka.AnalyticSpaceKunnethDimension

/-! Multiplicativity of the Euler characteristic via the convolution of two bounded sequences of cohomology dimensions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule BaseChange LeraySplitting Cohomology


namespace Kunneth
variable {W X Z : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} (sq : IsProduct j g)
variable {M : SheafOfModules.{0} X.R} {N : SheafOfModules.{0} Z.R}
variable (h : IsCompact (moduleSupport M)) (m : Coherent X.R M) (n : Coherent Z.R N)
variable (l : IsCompact (moduleSupport N))

open Curve

theorem alternating_mul {d a b : ℕ → ℕ} {A B : ℕ} (ha : ∀ i ≥ A, a i = 0)
    (hb : ∀ i ≥ B, b i = 0)
    (hd : ∀ r, d r = ∑ v ∈ Finset.antidiagonal r, a v.1 * b v.2) :
    alternating d = alternating a * alternating b := by
  let S := Finset.range A ×ˢ Finset.range B
  let deg := fun v : ℕ × ℕ => v.1+v.2
  let val := fun v : ℕ × ℕ => (-1 : ℤ)^v.1 * a v.1 * ((-1 : ℤ)^v.2 * b v.2)
  have t (v : ℕ × ℕ) (e : v ∈ S) : deg v ∈ Finset.range (A+B) := by
    simpa only [S,deg,Finset.mem_range,Finset.mem_product] using
      Nat.add_lt_add (Finset.mem_range.mp (Finset.mem_product.mp e).1)
        (Finset.mem_range.mp (Finset.mem_product.mp e).2)
  have z (v : ℕ × ℕ) (e : v ∉ S) : a v.1 * b v.2 = 0 := by
    by_cases k : v.1 < A
    · have w : B ≤ v.2 := le_of_not_gt fun u =>
        e (Finset.mem_product.mpr ⟨Finset.mem_range.mpr k,Finset.mem_range.mpr u⟩)
      rw [hb _ w,mul_zero]
    · rw [ha _ (le_of_not_gt k),zero_mul]
  have lim (r : ℕ) (hr : A+B ≤ r) : d r = 0 := by
    rw [hd]
    refine Finset.sum_eq_zero fun v e => z v fun a => ?_
    have w : deg v = r := Finset.mem_antidiagonal.mp e
    exact (Nat.not_lt_of_ge hr) (w ▸ Finset.mem_range.mp (t v a))
  have rect : (∑ v ∈ S, val v) = alternating a * alternating b := by
    rw [alternating_eq ha,alternating_eq hb,Finset.sum_mul_sum]
    exact Finset.sum_product _ _ val
  rw [alternating_eq lim,← rect,← Finset.sum_fiberwise_of_maps_to t]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hd,Nat.cast_sum,Finset.mul_sum]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun v e =>
    Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp e).2) ?_ ?_
  · intro v hv
    obtain ⟨j,k⟩ := Finset.mem_sdiff.mp hv
    rw [z v (fun s => k (Finset.mem_filter.mpr ⟨s,Finset.mem_antidiagonal.mp j⟩)),
      Nat.cast_zero,mul_zero]
  · intro v hv
    have e : v.1 + v.2 = r := (Finset.mem_filter.mp hv).2
    dsimp only [val]
    rw [← e,pow_add,Nat.cast_mul]
    ring

include sq h m n l in
theorem euler : chi W (exterior j g M N) = chi X M * chi Z N := by
  obtain ⟨a,u⟩ := number_bound h m
  obtain ⟨b,v⟩ := number_bound l n
  exact alternating_mul u v (antidiagonal sq h m n l)
end Kunneth
end Oka.Grauert.AnalyticSpace
