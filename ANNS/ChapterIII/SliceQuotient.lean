module

public import ANNS.ChapterIII.LocalRingLifts
public import ANNS.ChapterIII.QuotientSections

/-! # ANNS Mini-Exercise III.2.8(ii). The quotient sheaf on the ambient space -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Atlas Slice

variable {A : Atlas X} {B : Atlas Y} {S : Set X} {p q : S} {r s : ℕ}

namespace IsSubmanifold

variable (h : IsSubmanifold A S)

variable {U V : Opens X} {x : X}

theorem local_lifts : RingQuotient.HasLocalLifts h.restrictHom := by
  intro D s x hx
  obtain ⟨V,i,hv,t,ht⟩ := h.section_lift (U := D) s hx
  exact ⟨V,i,hv,t,Subtype.ext (funext ht)⟩

/-- The actual quotient by the full vanishing ideal on every open. -/
abbrev quotientPresheaf : (TopCat.of X).Presheaf CommRingCat.{0} :=
  RingQuotient.presheaf h.restrictHom

theorem vanishing_ker (s : A.Ring U) :
    s ∈ RingQuotient.ker h.restrictHom (op U) ↔
      ∀ y : U, y.val ∈ S → s.val y = 0 :=
  (h.kernel_iff s).trans (Atlas.mem_ideal s)

def quotient_sections (U : Opens X) :
    h.quotientPresheaf.obj (op U) ≃+* (A.Ring U ⧸ RingHom.ker (h.restriction U)) :=
  RingEquiv.refl _

/-- Sheafification is essential. Sections over an entire open need not lift globally. -/
abbrev quotient : (TopCat.of X).Sheaf CommRingCat.{0} :=
  RingQuotient.sheaf h.restrictHom

abbrev project : A.object.space.presheaf ⟶ h.quotient.obj :=
  RingQuotient.mk h.restrictHom

def quotientIso : h.quotient ≅ h.direct :=
  RingQuotient.comparison h.restrictHom h.local_lifts

theorem quotientIso_project : h.project ≫ h.quotientIso.hom.hom = h.restrictHom :=
  RingQuotient.descend_mk h.restrictHom

theorem quotientIso_apply (s : A.Ring U) :
    h.quotientIso.hom.hom.app (op U) (h.project.app (op U) s) = h.restriction U s :=
  congrArg (fun t : A.object.space.presheaf ⟶ h.direct.obj ↦ t.app (op U) s) h.quotientIso_project

end IsSubmanifold

end ANNS.ChapterIII.ComplexGeometry
