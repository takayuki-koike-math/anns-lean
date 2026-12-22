module

public import ANNSUedaBridge.AdicPlaneEvaluation

/-! # ANNS IV.2.20. The stalk isomorphism with Oka's analytic germs, uniformly along the base -/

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

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

def sectionOf {f : E → ℂ} (q : AnalyticOnNhd ℂ f U) : atlas.Ring U :=
  atlas.ofGood U f (fun x hx => good.mpr (q x hx))

theorem of_regular (h : p ∈ U) {f : E → ℂ} (q : AnalyticOnNhd ℂ f U) :
    read h (sectionOf q) = Oka.germAt f p (q p h) := by
  refine Oka.germAt_congr (regular (sectionOf q) h) (q p h) ?_
  filter_upwards [U.isOpen.mem_nhds h] with z hz
  exact section_value (sectionOf q) hz

theorem onto (p : E) : Surjective (atPoint p).hom := by
  intro a
  obtain ⟨f,hf,e⟩ := a.property
  let g : E → ℂ := fun z => f (z-p)
  have g0 : AnalyticAt ℂ g p := hf.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self p)
  obtain ⟨B,t,o,b⟩ := eventually_nhds_iff.mp g0.eventually_analyticAt
  let D : Opens E := ⟨B,o⟩
  have s : AnalyticOnNhd ℂ g D := fun x hx => t x hx
  refine ⟨germAt R (U:=D) b (sectionOf s),?_⟩
  rw [at_germ,of_regular]
  apply Subtype.ext
  rw [← e]
  exact Germ.coe_eq.mpr (Eventually.of_forall fun z => congrArg f (add_sub_cancel_right z p))

theorem one_to_one (p : E) : Injective (atPoint p).hom := by
  intro a b e
  obtain ⟨U,h,s,rfl⟩ := R.space.presheaf.exists_germ_eq a
  obtain ⟨V,k,t,rfl⟩ := R.space.presheaf.exists_germ_eq b
  rw [Evaluation.formula,Evaluation.formula] at e
  have q := (Oka.germAt_eq_iff (regular (U:=U) s h) (regular (U:=V) t k)).mp e
  obtain ⟨B,m,o,g⟩ := eventually_nhds_iff.mp q
  let W : Opens E := (U ⊓ V) ⊓ ⟨B,o⟩
  let i : W ⟶ U := homOfLE (inf_le_left.trans inf_le_left)
  let j : W ⟶ V := homOfLE (inf_le_left.trans inf_le_right)
  apply R.space.presheaf.germ_ext W ⟨⟨h,k⟩,g⟩ i j
  apply Subtype.ext
  funext z
  exact (section_value (U:=U) s (i.le z.property)).symm.trans
    ((m z.val z.property.2).trans (section_value (U:=V) t (j.le z.property)))

def chart (p : E) : LocalRing R p ≃+* Ambient :=
  RingEquiv.ofBijective (atPoint p).hom ⟨one_to_one p,onto p⟩

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
