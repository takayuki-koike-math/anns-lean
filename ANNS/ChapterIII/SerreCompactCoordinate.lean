module

public import ANNS.ChapterIII.SerreSchwartzSubspace

/-! # ANNS III.2.132. Compact control of a single coordinate. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SupportDuality

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4400
open Set Function Filter Topology Bornology
open scoped Pointwise
variable {E F : Type} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℂ F] [TopologicalSpace F]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem thin_of_compact_control (L : E →ₗ[ℂ] Y) {V : Set E}
    (v : V ∈ 𝓝 (0 : E)) (d : IsCompact (closure (L '' V))) {U : Set Y}
    (u : U ∈ 𝓝 (0 : Y)) : Thin (L ⁻¹' U) := by
  classical
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp u
  refine ⟨V,v,fun c => ?_⟩
  have cd : IsCompact ((fun z => c • z) '' closure (L '' V)) :=
    d.image (continuous_const.smul continuous_id)
  obtain ⟨S,s,b⟩ := Metric.totallyBounded_iff.mp cd.totallyBounded _ (half_pos hε)
  let T := insert 0 S
  let : Finite T := (s.insert 0).to_subtype
  have key (x : E) : ∃ a : T, x ∈ V → dist (c • L x) a.val < ε / 2 := by
    by_cases hx : x ∈ V
    · have hx' := b (mem_image_of_mem _ (subset_closure (mem_image_of_mem L hx)))
      obtain ⟨y,hy⟩ := mem_iUnion.mp hx'
      obtain ⟨t,ht⟩ := mem_iUnion.mp hy
      exact ⟨⟨y,mem_insert_of_mem _ t⟩,fun _ => ht⟩
    exact ⟨⟨0,mem_insert _ _⟩,fun hx' => (hx hx').elim⟩
  choose f hf using key
  refine ⟨T,inferInstance,f,fun x hx y hy e => ?_⟩
  rw [mem_preimage,map_smul,map_sub,smul_sub]
  apply h
  rw [Metric.mem_ball,dist_zero_right,← dist_eq_norm]
  have t := hf x hx
  rw [e] at t
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add t (hf y hy)).trans_eq (add_halves _))

end ANNS.ChapterIII.SupportDuality

