module

public import Oka.HyperExtension

/-! Naturality of the comparison with extension by zero from nonnegative degrees. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex
open scoped Classical
namespace Oka.Grauert.Hyper
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 128000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
open ComplexShape
variable {K L : CochainComplex C ℕ} (u : K ⟶ L)

theorem extension_map :
    (F.mapHomologicalComplex (.up ℤ)).map (extendMap u embeddingUpNat) ≫
      (mapExtendIso F L).hom =
    (mapExtendIso F K).hom ≫
      extendMap ((F.mapHomologicalComplex (.up ℕ)).map u) embeddingUpNat := by
  ext n
  rcases le_or_gt 0 n with v|v
  · obtain ⟨m,rfl⟩ := Int.eq_ofNat_of_zero_le v
    simp only [comp_f,mapExtendIso,Hom.isoOfComponents_hom_f,extendComponent_nat,
      Functor.mapHomologicalComplex_map_f,extendMap_f _ embeddingUpNat (i := m) (i' := (m : ℤ)) rfl,
      Iso.trans_hom,Functor.mapIso_hom,Iso.symm_hom]
    simp [assoc]
  · exact (CochainComplex.isZero_of_isStrictlyGE
      (((F.mapHomologicalComplex (.up ℕ)).obj L).extend embeddingUpNat) 0 n v).eq_of_tgt _ _

theorem homology_extension_map (q : ℕ) :
    homologyMap ((F.mapHomologicalComplex (.up ℤ)).map (extendMap u embeddingUpNat)) q ≫
      (homologyExtendIso F L q).hom =
    (homologyExtendIso F K q).hom ≫ homologyMap ((F.mapHomologicalComplex (.up ℕ)).map u) q := by
  simp only [homologyExtendIso,Iso.trans_hom,homologyMapIso_hom]
  rw [← assoc,← homologyMap_comp,extension_map,homologyMap_comp,assoc,assoc,
    extendHomologyIso_hom_naturality]
end Oka.Grauert.Hyper
