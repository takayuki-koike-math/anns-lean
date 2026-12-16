module

public import Oka.CutDescent
public import Oka.CutHolomorphic

/-! Evaluation is defined on every subexponential family and its values form a null sequence. -/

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
variable {s : Coeff A.R U} {k : L ≤ U} {x : Grid → Coeff A.R U}



theorem hol_total (h : OpenCut A s k) : Total (hol sm U) (hol sm L) (coeffAxis s k) := by
  let _ := (hol sm L).metric
  intro v hv
  have ht := (hol_rapid sm _).mp hv
  choose y hy using fun i => hol_series sm h ht i 0
  refine ⟨y,(hol_zero sm _).mpr ?_,fun i => by simpa only [zero_add] using hy i⟩
  intro K
  obtain ⟨r,hr,hl,hb⟩ := h.bound.compact K
  obtain ⟨u,hu,hv⟩ := exists_between hl
  have up := hr.trans_lt hu
  have hc : Continuous (Opens.inclusion k) := continuous_subtypeVal.subtype_mk _
  obtain ⟨C,hC,hT,he⟩ := ht (K.map _ hc) u up hv
  have hq := hasSum_geometric_of_lt_one (div_nonneg hr up.le) ((div_lt_one up).mpr hu)
  have hp : 0 ≤ (1-r/u)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one up).mpr hu).le)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _
    (show Tendsto (fun i => (1-r/u)⁻¹ * C i) atTop (𝓝 0) from by
      simpa using hT.const_mul (1-r/u)⁻¹)
  intro i
  apply (ContinuousMap.norm_le _ (mul_nonneg hp (hC _))).mpr
  intro p
  have hh := hol_series_ev sm (hy i) p.val
  simp only [zero_add] at hh
  apply hh.norm_le_of_bounded (hq.mul_right _)
  intro n
  rw [norm_mul,norm_pow]
  have e : ‖A.ev (Opens.inclusion k p.val) s‖ ≤ r := by
    simpa only [A.res] using hb p
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) e n)
    (norm_nonneg _)).trans
  have hh' : u^n * ‖A.ev (Opens.inclusion k p.val) (v (i,n))‖ ≤ C i :=
    he i n ⟨_,mem_image_of_mem _ p.property⟩
  rw [div_pow]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hh' (pow_nonneg hr n)]

end Oka.Grauert.Cut
