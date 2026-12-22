module

public import ANNS.ChapterIII.RelativeFunctor

/-! # ANNS III.2.71–72. Composition of extensions over smaller exceptional sets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {M N : LocRingSpC} {φ : L ⟶ T} {ψ : C ⟶ T}
namespace Extension

variable (D : Extension i ρ W) (E : Extension i φ W)

variable {f : S ⟶ L} {τ : G ⟶ E.total} {Z : Set E.total.space}

theorem image_subset {A : Set L.space} (ha : A ⊆ φ.val.base ⁻¹' (i.val.base ⁻¹' W)) :
    E.patch.lift.val.base '' A ⊆ E.proj.val.base ⁻¹' W := by
  rintro _ ⟨x,hx,rfl⟩
  rw [mem_preimage,E.patch.point]
  exact ha hx

theorem image_analytic {A : Set L.space} (ha : A ⊆ φ.val.base ⁻¹' (i.val.base ⁻¹' W))
    (hs : AnalyticSubset L A) :
    AnalyticSubset E.total (E.patch.lift.val.base '' A) := by
  apply analytic_image E.patch.lift (analytic_preimage E.modification.analytic E.proj)
    (E.patch.above_support E.support) hs
  rwa [← E.patch.compare_set]

def join (F : Square E.patch.lift f τ) (a : Over τ Z)
    (hz : Z ⊆ E.proj.val.base ⁻¹' W) : Extension i (f ≫ φ) W :=
  ⟨G,τ ≫ E.proj,a.comp E.modification E.modification.analytic E.modification.downstairs
    subset_rfl hz,E.patch.compose F,E.support⟩

theorem map_closed (F : Square E.patch.lift f τ) (a : Over τ Z)
    (hz : Z ⊆ E.proj.val.base ⁻¹' W) (D : Extension i (f ≫ φ) W)
    (u : D.total ⟶ E.total) (hu : u ≫ E.proj = D.proj)
    (hd : D.patch.lift ≫ u = f ≫ E.patch.lift) : Over u Z := by
  let J := E.join F a hz
  let e : D.total ≅ G := D.compare J
  have he : u = e.hom ≫ τ := by
    apply D.ext_map E hu
    · rw [Category.assoc]
      exact D.compare_proj J
    · rw [hd,← Category.assoc,show D.patch.lift ≫ e.hom = F.lift from D.compare_patch J,F.comm]
  rw [he]
  exact (iso_over D.modification.source a.source D.modification.sourceReduced a.sourceReduced e).comp
    a a.analytic a.downstairs subset_rfl (empty_subset _)

end Extension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
