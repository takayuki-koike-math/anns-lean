module

public import ANNSUedaBridge.FormalColimitAssemble

/-! # ANNS IV.2.25. The map of ringed spaces and its reduction on stalks -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalPrinciple.Change.FormalSpace.Colimit

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence LocRingSpC
open JetStage Tower

variable {R S T : LocRingSpC} {J : DefiningIdeal R}
    {m n : ℕ}

variable (s : Cocone (spaces J))

def sheafMorphism :
    s.pt.space.presheaf ⟶
      (TopCat.Presheaf.pushforward CommRingCat (baseMap s)).obj (space J).presheaf where
  app U := CommRingCat.ofHom (sections s U.unop)
  naturality := by
    intro U V i
    apply ConcreteCategory.hom_ext
    intro t
    exact sections_res s i.unop t

def ringedMap : (space J).toRingedSpace ⟶ s.pt.space.toRingedSpace :=
  definition_3_92 (baseMap s) (ObjectProperty.homMk (sheafMorphism s))

theorem reduced_germ (p : J.base) (n : ℕ) {U : Opens s.pt.space} (u : baseMap s p ∈ U)
    (t : Sections s.pt.space U) :
    reduction J p n ((ringedMap s).hom.stalkMap p (germAt s.pt u t)) =
      pointPull s n p (germAt s.pt u t) := by
  have e := PresheafedSpace.stalkMap_germ_apply (ringedMap s).hom U p u t
  refine (congrArg (reduction J p n) e).trans ?_
  rw [reduction_formula]
  exact (congrArg (level _ n) (Model.value_germ J p (U:=pullOpen s U) u
    (sections s U t))).trans (value_sections s t p u n)

theorem reduced_pull (p : J.base) (n : ℕ) (a : LocalRing s.pt (baseMap s p)) :
    reduction J p n ((ringedMap s).hom.stalkMap p a) = pointPull s n p a := by
  obtain ⟨U,u,t,rfl⟩ := s.pt.space.presheaf.exists_germ_eq a
  exact reduced_germ s p n u t

theorem local_stalkMap (p : J.base) : IsLocalHom ((ringedMap s).hom.stalkMap p).hom := by
  constructor
  intro a ha
  have v : IsUnit (reduction J p 0 ((ringedMap s).hom.stalkMap p a)) :=
    ha.map (reduction J p 0)
  rw [reduced_pull] at v
  have w := v.map (analyticStalk J 0 p)
  rw [analytic_point] at w
  exact (pullAt_local (leg s 0) (base_eq s 0 p)).map_nonunit a w

def localMap : space J ⟶ s.pt.space :=
  localMorph (ringedMap s) (local_stalkMap s)

end FormalPrinciple.Change.FormalSpace.Colimit
end
end ANNS.ChapterIV.JetTopology
