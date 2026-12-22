module

public import ANNS.ChapterIII.RelativeExtension

/-! # ANNS III.2.71–72. Extending the transition morphisms of a tower -/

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

theorem map_exists (f : S ⟶ L) (hf : f ≫ φ = ρ) :
    ∃! p : D.total ⟶ E.total, p ≫ E.proj = D.proj ∧
      D.patch.lift ≫ p = f ≫ E.patch.lift := by
  have hc : (f ≫ E.patch.lift) ≫ E.proj = D.patch.lift ≫ D.proj := by
    rw [Category.assoc,E.patch.comm,← Category.assoc,hf,D.patch.comm]
  have h : ∀ {C : LocRingSpC} (a : C ⟶ S) (b : C ⟶ R.restrict (outside D.modification.analytic)),
      LocallyRingedSpace.IsOpenImmersion a.val → LocallyRingedSpace.IsOpenImmersion b.val →
      a ≫ D.patch.lift = b ≫ D.off.lift → a ≫ f ≫ E.patch.lift = b ≫ E.off.lift := by
    intro C a b _ _ e
    apply E.off.unique_off
    · rw [Category.assoc,hc,← Category.assoc,e,Category.assoc,D.off.on_id,
        Category.assoc,E.off.on_id]
    · rw [Category.assoc,hc,← Category.assoc,e,Category.assoc,D.off.on_id]
      rintro _ ⟨x,rfl⟩
      exact ⟨b.val.base x,rfl⟩
  obtain ⟨p,⟨hp,hp'⟩,_⟩ := glue _ _ D.cover (f ≫ E.patch.lift) E.off.lift h
  have he : p ≫ E.proj = D.proj := by
    refine hom_ext _ _ D.cover ?_ ?_
    · rw [← Category.assoc,hp,hc]
    · rw [← Category.assoc,hp',E.off.on_id,D.off.on_id]
  exact ⟨p,⟨he,hp⟩,fun q hq => D.ext_map E hq.1 he (hq.2.trans hp.symm)⟩

def map (f : S ⟶ L) (hf : f ≫ φ = ρ) : D.total ⟶ E.total :=
  (D.map_exists E f hf).exists.choose

theorem map_proj (f : S ⟶ L) (hf : f ≫ φ = ρ) :
    D.map E f hf ≫ E.proj = D.proj := (D.map_exists E f hf).exists.choose_spec.1

theorem map_patch (f : S ⟶ L) (hf : f ≫ φ = ρ) :
    D.patch.lift ≫ D.map E f hf = f ≫ E.patch.lift :=
  (D.map_exists E f hf).exists.choose_spec.2

end Extension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
