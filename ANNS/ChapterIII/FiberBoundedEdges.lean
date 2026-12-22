module

public import ANNS.ChapterIII.FiberBaseCoordinate

/-! # ANNS III.2.209. Uniform bounds on compact sets of double overlaps pass through continuous linear functionals. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2190000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Scalar

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open Set Function Filter Topology ComplexGeometry ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology Topology
variable {Y : Type} [TopologicalSpace Y] (L : ComplexGeometry.Atlas Y)
variable (S : IsComplexSpace L.object)
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
variable {I J : Type} {U : I → Opens Y} {V : J → Opens Y}
variable {W Z : Opens Y} {x : Y} {i j k : I}
open Oka.Grauert.AnalyticSpace
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] models

variable (z : ℤ → cycles L S U)

def BoundedEdges : Prop :=
  ∀ i j, ∀ K : Set ↥(U i ⊓ U j), IsCompact K →
    ∃ M : ℝ, ∀ n : ℤ, ∀ x ∈ K, ‖edgeFunction L S (z n).val i j x‖ ≤ M

theorem edge_scale (a : ℂ) (t : cycles L S U) (i j : I) (x : ↥(U i ⊓ U j)) :
    edgeFunction L S (a • t : cycles L S U).val i j x = a * edgeFunction L S t.val i j x := by
  have e := entry_smul L S a t x.property.1 x.property.2
  rwa [entry_eq L S _ x.property.1 x.property.2,entry_eq L S _ x.property.1 x.property.2] at e

theorem edge_null (i j : I) (x : ↥(U i ⊓ U j)) :
    edgeFunction L S (0 : cycles L S U).val i j x = 0 := rfl

variable (b : BoundedEdges L S z)
include b

theorem bounded_tendsto {a : ℕ → ℂ} (h : Tendsto a atTop (𝓝 0)) (s : ℕ → ℤ) :
    let _ := cycleTopology L S U
    Tendsto (fun k => a k • z (s k)) atTop (𝓝 0) := by
  let _ := cycleTopology L S U
  apply cycle_limit L S
  intro i j
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨M,hM⟩ := b i j K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have d : Tendsto (fun k => ‖a k‖ * M) atTop (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using h.norm.mul_const M
  filter_upwards [d.eventually (gt_mem_nhds hε)] with n hn
  intro x hx
  rw [edge_null,dist_zero_left,edge_scale,norm_mul]
  exact (mul_le_mul_of_nonneg_left (hM _ x hx) (norm_nonneg _)).trans_lt hn

theorem bounded_functional (p : cycles L S U →ₗ[ℂ] ℂ)
    (c : let _ := cycleTopology L S U; Continuous p) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℤ, ‖p (z n)‖ ≤ M := by
  let _ := cycleTopology L S U
  by_contra! d
  choose s hs using fun k : ℕ => d ((k:ℝ)+1) (by positivity)
  have q : Tendsto (fun n : ℕ => ((n:ℂ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have v := (c.tendsto _).comp (bounded_tendsto L S z b q s)
  rw [map_zero] at v
  obtain ⟨k,hk,hd⟩ := ((eventually_gt_atTop 0).and
    (v.eventually (Metric.ball_mem_nhds (0:ℂ) zero_lt_one))).exists
  change p ((k:ℂ)⁻¹ • z (s k)) ∈ Metric.ball (0:ℂ) 1 at hd
  rw [Metric.mem_ball,dist_zero_right,map_smul,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,
    inv_mul_lt_iff₀ (by exact_mod_cast hk),mul_one] at hd
  exact (hs k).not_ge (hd.le.trans (le_add_of_nonneg_right one_pos.le))

end ANNS.ChapterIII.FiberExpansion.Scalar
