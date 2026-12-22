module

public import ANNS.ChapterIII.SelectedExpansion
public import Oka.CartanFunctions

/-! # ANNS III.2.179. Polynomial approximation inside any algebra containing the affine coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


variable {X ι : Type} [TopologicalSpace X] [Fintype ι]
    {K : Set X} {ε : ℝ} {u : X → ι → ℂ} (S : Subalgebra ℂ (X → ℂ))

/-- A finite sum of coordinate monomials works for every prescribed compactum. -/
theorem entire (hu : Continuous u) (hS : ∀ i, (fun x => u x i) ∈ S)
    {f : (ι → ℂ) → ℂ} (hf : AnalyticOnNhd ℂ f univ)
    (hk : IsCompact K) (he : 0 < ε) :
    ∃ g ∈ S,∀ x ∈ K,‖f (u x) - g x‖ < ε := by
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hu.continuousOn
  let R := fun _ : ι => |C| + 1
  have hs : u '' K ⊆ {z : ι → ℂ | ∀ i, ‖z i‖ < R i} := by
    rintro _ ⟨x,hx,rfl⟩ i
    exact ((norm_le_pi_norm (u x) i).trans ((hC x hx).trans (le_abs_self C))).trans_lt
      (lt_add_one _)
  obtain ⟨c,_,hc⟩ := PowerSeries.remark_1_23_coordinates (R:=R)
    (fun i => by dsimp [R]; positivity) (hf.mono (subset_univ _))
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hk.image hu)).mp (hc.mono hs)
  obtain ⟨T,hT⟩ := (Metric.tendstoUniformlyOn_iff.mp ht ε he).exists
  refine ⟨∑ a ∈ T, algebraMap ℂ (X → ℂ) (c a) *
    ∏ i, (fun x => u x i) ^ a i, S.sum_mem (fun a _ => S.mul_mem (S.algebraMap_mem _)
      (S.prod_mem (fun i _ => S.pow_mem (hS i) (a i)))),fun x hx => ?_⟩
  simpa [dist_eq_norm,Finset.sum_apply,Finset.prod_apply] using hT (u x) ⟨x,hx,rfl⟩

end ANNS.ChapterIII.CurveRunge
