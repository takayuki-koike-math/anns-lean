module

public import ANNSUedaBridge.AdicHolFormal

/-! # ANNS IV.2.20–24. Injectivity and the exact common-domain criterion -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

theorem disc (h : c ∈ U) :
    ∃ W : Opens ℂ,c ∈ W ∧ W ≤ U ∧ IsPreconnected (W : Set ℂ) := by
  obtain ⟨r,v,t⟩ := Metric.isOpen_iff.mp U.isOpen c h
  exact ⟨⟨Metric.ball c r,Metric.isOpen_ball⟩,Metric.mem_ball_self v,
    t,(convex_ball c r).isPreconnected⟩

theorem compare_injective (c : ℂ) : Injective (compare c) := by
  intro a b e
  obtain ⟨U,h,s,rfl⟩ := formal.exists_germ_eq a
  obtain ⟨V,k,t,rfl⟩ := formal.exists_germ_eq b
  obtain ⟨W,l,i,j⟩ := disc (show c ∈ U ⊓ V from ⟨h,k⟩)
  let u : W ⟶ U := homOfLE (i.trans inf_le_left)
  let v : W ⟶ V := homOfLE (i.trans inf_le_right)
  rw [← formal.germ_res_apply u c l s,← formal.germ_res_apply v c l t,
    compare_germ,compare_germ] at e
  exact formal.germ_ext W l u v (PowerSeries.map_injective _ (determined l j) e)

theorem common_iff (a : PowerSeries (O c)) :
    a ∈ (compare c).range ↔
      ∃ U : Opens ℂ, ∃ h : c ∈ U, ∀ n, PowerSeries.coeff n a ∈ (toGerm h).range := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨U,h,s,rfl⟩ := formal.exists_germ_eq x
    refine ⟨U,h,fun n => ⟨PowerSeries.coeff n s,?_⟩⟩
    rw [compare_germ,PowerSeries.coeff_map]
  rintro ⟨U,h,v⟩
  choose f hf using v
  refine ⟨formal.germ U c h (PowerSeries.mk f),?_⟩
  rw [compare_germ]
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,hf]

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
