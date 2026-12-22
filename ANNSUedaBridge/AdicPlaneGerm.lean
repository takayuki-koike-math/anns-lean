module

public import ANNSUedaBridge.AdicCylinderCoefficients
public import ANNSUedaBridge.AdicHolCompletion

/-! # ANNS IV.2.20. Comparison with the stalk of the sheaf of series on the base -/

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

open scoped Classical
namespace Cylinder.Plane
open Oka (HolGerm)
open ANNS.HolomorphicGerm
open Metric

abbrev Ambient := Ring ℂ
abbrev expansion : Ambient →+* PowerSeries (O 0) := (splitAxis ℂ).expansionMap

theorem range (a : Ambient) : expansion a ∈ (CommonDomain.compare 0).range := by
  obtain ⟨f,h,e⟩ := a.property
  have eq : Oka.HolGerm.ofFun f h = a := Subtype.ext e
  rw [← eq,CommonDomain.common_iff]
  obtain ⟨r,p,b⟩ := cylinder_exists h
  let U : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have z : (0 : ℂ) ∈ U := mem_ball_self p
  refine ⟨U,z,?_⟩
  intro n
  have q : AnalyticOnNhd ℂ (coefficient f n) U := common p b n
  refine ⟨CommonDomain.sectionOf q,?_⟩
  rw [CommonDomain.germ_section]
  exact (formula n h).symm

def analyticMap : Ambient →+* CommonDomain.formal.stalk (0 : ℂ) where
  toFun a := (range a).choose
  map_one' := by
    apply CommonDomain.compare_injective
    rw [(range _).choose_spec,map_one,map_one]
  map_zero' := by
    apply CommonDomain.compare_injective
    rw [(range _).choose_spec,map_zero,map_zero]
  map_mul' a b := by
    apply CommonDomain.compare_injective
    rw [(range _).choose_spec,map_mul,map_mul,(range _).choose_spec,(range _).choose_spec]
  map_add' a b := by
    apply CommonDomain.compare_injective
    rw [(range _).choose_spec,map_add,map_add,(range _).choose_spec,(range _).choose_spec]

theorem commutes (a : Ambient) :
    CommonDomain.compare 0 (analyticMap a) = expansion a :=
  (range a).choose_spec

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
