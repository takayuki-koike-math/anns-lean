module

public import ANNS.ChapterIII.SelectedExpansion
public import ANNS.ChapterIII.HartogsSeparate

/-! # ANNS III.1.18 (ii). Total-degree partial sums in the original coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 390000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι] {f : (ι → ℂ) → ℂ} {x : ι → ℂ} {D : Set (ι → ℂ)}

def degrees (ι : Type) [Fintype ι] (N : ℕ) : Finset (ι → ℕ) :=
  (Finset.range (N+1)).biUnion (indices ι)

theorem mem_degrees {a : ι → ℕ} {N : ℕ} : a ∈ degrees ι N ↔ ∑ i, a i ≤ N := by
  simp [degrees,Finset.mem_biUnion,mem_indices]

def sumTo (c : (ι → ℕ) → ℂ) (x : ι → ℂ) (N : ℕ) (z : ι → ℂ) :=
  ∑ a ∈ degrees ι N, c a * ∏ i, (z i - x i) ^ a i

def UniformSeries (D : Set (ι → ℂ)) (f : (ι → ℂ) → ℂ) : Prop :=
  ∀ x ∈ D, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ D ∧
    ∃ c : (ι → ℕ) → ℂ, TendstoUniformlyOn (sumTo c x) f atTop U

theorem sumTo_analytic (c : (ι → ℕ) → ℂ) (x : ι → ℂ) (N : ℕ) (z : ι → ℂ) :
    AnalyticAt ℂ (sumTo c x N) z := by
  refine Finset.analyticAt_fun_sum _ (f := fun a (z : ι → ℂ) ↦ c a * ∏ i, (z i - x i)^a i)
    fun a _ ↦ analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ (f := fun i (z : ι → ℂ) ↦ (z i - x i)^a i) fun i _ ↦ ?_
  exact (((ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).analyticAt z).sub analyticAt_const).pow _

theorem sumTo_blocks (P : FormalMultilinearSeries ℂ (W ι) ℂ) (x : ι → ℂ) (N : ℕ) (z : ι → ℂ) :
    sumTo (coefficients P) x N z = ∑ k ∈ Finset.range (N+1),
      P k (fun _ ↦ (EuclideanSpace.equiv ι ℂ).symm (z-x)) := by
  let v := (EuclideanSpace.equiv ι ℂ).symm (z-x)
  change polynomialSum (coefficients P) ((Finset.range (N+1)).biUnion (indices ι)) v = _
  rw [← truncation_eq,truncation]
  simp only [block_coefficients,v]

theorem UniformSeries.analytic (hf : UniformSeries D f) : AnalyticOnNhd ℂ f D := by
  intro x hx
  obtain ⟨U,hU,hx',_,c,hc⟩ := hf x hx
  have hd (N : ℕ) : DifferentiableOn ℂ (sumTo c x N) U :=
    fun z _ ↦ (sumTo_analytic c x N z).differentiableAt.differentiableWithinAt
  exact Oka.Cauchy.analyticOnNhd_of_differentiableOn hU
    (Oka.Preparation.holomorphic_locally_uniform_limit_fderiv hU hd
      hc.tendstoLocallyUniformlyOn).1 _ hx'

end ANNS.ChapterIII.PowerSeries
