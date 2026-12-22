module

public import ANNSUedaBridge.FormalCylinderDomain

/-! # ANNS IV.2.10. Global holomorphic sections from locally represented germs -/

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

theorem regular_readSection (s : HolRing V) (x : V) :
    (fun y => readSection V y s) ∈ regular (addr V) x := by
  obtain ⟨f,hf,e⟩ := (Atlas.domain_section_iff s.val).mp s.property
  exact ⟨f,Eventually.of_forall fun z => ⟨_,readSection_spec s f hf e z⟩⟩

theorem readSection_value (s : HolRing V) (x : V) :
    Oka.HolGerm.value (readSection V x s) = s.val x := by
  obtain ⟨f,hf,e⟩ := (Atlas.domain_section_iff s.val).mp s.property
  rw [readSection_spec s f hf e x,Oka.germAt_value]
  exact e x

theorem readSection_ext {s t : HolRing V} (h : ∀ x, readSection V x s = readSection V x t) :
    s = t := by
  refine Subtype.ext (funext fun x => ?_)
  rw [← readSection_value,← readSection_value,h x]

theorem germs_of_values {g : V → G d} {x : V} (hg : g ∈ regular (addr V) x)
    {f : E d → ℂ} (h : ∀ z, f (addr V z) = Oka.HolGerm.value (g z)) :
    ∃ u : AnalyticAt ℂ f (addr V x), Oka.germAt f (addr V x) u = g x := by
  obtain ⟨k,hk⟩ := hg
  have t : k =ᶠ[𝓝 (addr V x)] f := by
    rw [← (addr_open V).map_nhds_eq x]
    rw [Filter.EventuallyEq,Filter.eventually_map]
    filter_upwards [hk] with z hz
    obtain ⟨u,e⟩ := hz
    rw [h z,e,Oka.germAt_value]
  obtain ⟨u,e⟩ := hk.self_of_nhds
  exact ⟨u.congr t,(Oka.germAt_congr _ u t.symm).trans e.symm⟩

theorem realize_section (g : V → G d) (h : ∀ x : V, g ∈ regular (addr V) x) :
    ∃ s : HolRing V, ∀ x : V, readSection V x s = g x := by
  let f := Function.extend (addr V) (fun z => Oka.HolGerm.value (g z)) 0
  have k (x : V) := germs_of_values (h x) (f:=f) (fun z =>
    (addr_open V).injective.extend_apply _ _ z)
  have hf : AnalyticOnNhd ℂ f (ambientOpen U V) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (k ⟨x,hx⟩).choose
  refine ⟨analyticSection V f hf,fun x => ?_⟩
  exact (readSection_spec _ f hf (fun _ => rfl) x).trans (k x).choose_spec

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
