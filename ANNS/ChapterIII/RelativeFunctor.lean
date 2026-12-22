module

public import ANNS.ChapterIII.RelativeMorphism

/-! # ANNS III.2.71–72. Uniqueness and composition of extensions -/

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

theorem map_id : D.map D (𝟙 S) (Category.id_comp ρ) = 𝟙 D.total := by
  refine D.ext_map D (D.map_proj _ _ _) (Category.id_comp _) ?_
  rw [D.map_patch,Category.id_comp,Category.comp_id]

theorem map_comp (H : Extension i ψ W)
    (f : S ⟶ L) (g : L ⟶ C) (hf : f ≫ φ = ρ) (hg : g ≫ ψ = φ)
    (he : (f ≫ g) ≫ ψ = ρ) :
    D.map E f hf ≫ E.map H g hg = D.map H (f ≫ g) he := by
  refine D.ext_map H ?_ (D.map_proj _ _ _) ?_
  · rw [Category.assoc,E.map_proj,D.map_proj]
  · rw [← Category.assoc,D.map_patch,Category.assoc,E.map_patch,D.map_patch,Category.assoc]

theorem inverse_map (J : Extension i ρ W) :
    D.map J (𝟙 _) (Category.id_comp _) ≫ J.map D (𝟙 _) (Category.id_comp _) = 𝟙 _ := by
  refine D.ext_map D ?_ (Category.id_comp _) ?_
  · rw [Category.assoc,J.map_proj,D.map_proj]
  · rw [← Category.assoc,D.map_patch,Category.id_comp,J.map_patch,Category.id_comp,
      Category.comp_id]

def compare (J : Extension i ρ W) : D.total ≅ J.total where
  hom := D.map J (𝟙 S) (Category.id_comp _)
  inv := J.map D (𝟙 S) (Category.id_comp _)
  hom_inv_id := D.inverse_map J
  inv_hom_id := J.inverse_map D

theorem compare_proj (J : Extension i ρ W) : (D.compare J).hom ≫ J.proj = D.proj :=
  D.map_proj J (𝟙 S) (Category.id_comp _)

theorem compare_patch (J : Extension i ρ W) :
    D.patch.lift ≫ (D.compare J).hom = J.patch.lift :=
  (D.map_patch J (𝟙 S) (Category.id_comp _)).trans (Category.id_comp _)

end Extension

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
