module

public import ANNS.ChapterIII.ClosedRestriction

/-! # ANNS III.2.28. Local lifts to the ambient space and direct image of the quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace DefiningIdeal

variable (J : DefiningIdeal R)

theorem section_lift (s : J.ring (J.pre U)) (hx : x ∈ U) :
    ∃ (V : Opens R.space) (i : V ≤ U), x ∈ V ∧ ∃ t : Sections R.space V, ∀ p : J.pre V,
      (J.restriction V t).val p = s.val ⟨p.val,i p.property⟩ := by
  by_cases h : x ∈ J.support
  · let p : J.pre U := ⟨⟨x,h⟩,hx⟩
    obtain ⟨D,hd,k,V,i,t,ht⟩ := s.property p
    obtain ⟨W,rfl⟩ := J.pre_surjective D
    let E := (U ⊓ W) ⊓ V
    have ie : E ≤ U := inf_le_left.trans inf_le_left
    let j : E ⟶ V := homOfLE inf_le_right
    refine ⟨E,ie,⟨⟨hx,hd⟩,i hd⟩,R.space.presheaf.map j.op t,fun y ↦ ?_⟩
    exact (J.proj_res j y.val y.property t).trans (ht ⟨y.val,y.property.1.2⟩)
  let V : Opens R.space := ⟨J.supportᶜ,J.closed.isOpen_compl⟩
  exact ⟨U ⊓ V,inf_le_left,⟨hx,h⟩,0,fun p ↦ False.elim (p.property.2 p.val.property)⟩

theorem local_lifts : RingQuotient.HasLocalLifts J.restrictHom := by
  intro D s x hx
  obtain ⟨V,i,hv,t,ht⟩ := J.section_lift (U := D) s hx
  exact ⟨V,i,hv,t,Subtype.ext (funext ht)⟩

abbrev quotientPresheaf := RingQuotient.presheaf J.restrictHom

def quotient_sections (U : Opens R.space) :
    J.quotientPresheaf.obj (op U) ≃+* (Sections R.space U ⧸ J.onOpen U) :=
  Ideal.quotEquivOfEq (J.kernel_eq U)

abbrev quotient := RingQuotient.sheaf J.restrictHom

abbrev project : R.space.presheaf ⟶ J.quotient.obj := RingQuotient.mk J.restrictHom

def quotientIso : J.quotient ≅ J.direct :=
  RingQuotient.comparison J.restrictHom J.local_lifts

theorem quotientIso_project : J.project ≫ J.quotientIso.hom.hom = J.restrictHom :=
  RingQuotient.descend_mk J.restrictHom

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
