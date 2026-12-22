module

public import ANNSUedaBridge.FormalCylinderCriterion
public import ANNS.ChapterIII.ManifoldLocalRings

/-! # ANNS IV.2.10. Holomorphic functions on a common open and their germs -/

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
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

abbrev HolRing (V : Opens U) := (Atlas.domain U).Ring V

abbrev addr (V : Opens U) (x : V) : E d := x.val.val

theorem addr_open (V : Opens U) : Topology.IsOpenEmbedding (addr V) :=
  U.isOpen.isOpenEmbedding_subtypeVal.comp V.isOpen.isOpenEmbedding_subtypeVal

theorem addr_cont (V : Opens U) : Continuous (addr V) := (addr_open V).continuous

def analyticSection (V : Opens U) (f : E d → ℂ) (h : AnalyticOnNhd ℂ f (ambientOpen U V)) :
    HolRing V :=
  ⟨fun x => f (addr V x),Atlas.domain_section_iff _ |>.mpr ⟨f,h,fun _ => rfl⟩⟩

open scoped HolStalk

def localChart (p : U) : LocalRing (model U) p ≃+* G d :=
  (domainStalk p).symm.trans (Holomorphic.stalkEquiv p)

def readSection (V : Opens U) (p : V) : HolRing V →+* G d :=
  (Holomorphic.sectionAt p.property).comp (Atlas.domainSections U V).symm.toRingHom

theorem chart_germ (p : V) (s : HolRing V) :
    localChart (U:=U) p.val (germAt (model U) p.property s) = readSection V p s := by
  obtain ⟨t,rfl⟩ := (Atlas.domainSections U V).surjective s
  change localChart _ ((model U).space.presheaf.germ _ _ _ _) = _
  rw [← domainStalk_germ,localChart,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  change Holomorphic.stalkEquiv _ _ = Holomorphic.sectionAt p.property
    ((Atlas.domainSections U V).symm _)
  rw [RingEquiv.symm_apply_apply,Holomorphic.stalkEquiv_germ]

theorem readSection_spec (s : HolRing V) (f : E d → ℂ)
    (hf : AnalyticOnNhd ℂ f (ambientOpen U V)) (e : ∀ x : V, f (addr V x) = s.val x)
    (x : V) :
    readSection V x s = Oka.germAt f (addr V x) (hf _ ⟨x.val,x.property,rfl⟩) := by
  have g : Atlas.domainSections U V (sectionOfAnalytic U V f hf) = s := by
    refine Subtype.ext (funext fun z => ?_)
    rw [Atlas.domainSections_apply,sectionValue_ofAnalytic]
    exact e z
  rw [← g,readSection,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply]
  exact Holomorphic.sectionAt_ofAnalytic x.property f hf

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
