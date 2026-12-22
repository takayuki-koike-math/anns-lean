module

public import Oka.HyperTermAlignment

/-! The homology of the first page expressed as cohomology of a cochain complex of images, using any compatible normalization. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Pretriangulated Triangulated ComposableArrows ZeroObject
open scoped Classical
namespace Oka.Grauert.Hyper.Terms
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 172000
universe v u v' u' w w'
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]
variable {X Y : C} (F : C ⥤ D) [F.Additive]
variable [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] [EnoughInjectives C]
variable (K : CochainComplex.Plus C) (l : ℤ)
variable (q : ℤ)
variable {G : C ⥤ D} (b : slot F (0+l) (0+q+l) ≅ G)
variable [G.PreservesZeroMorphisms]

abbrev pageRow (p : ℤ) :=
  ((first F K l).page 1).sc' (p-1,q) (p,q) (p+1,q)

abbrev applied (G : C ⥤ D) [G.PreservesZeroMorphisms] :=
  (G.mapHomologicalComplex (.up ℤ)).obj K.obj

def triple (p : ℤ) :
    pageRow F K l q p ≅ (applied K G).sc' (p-1+l) (p+l) (p+1+l) :=
  ShortComplex.isoMk (identify F K l q b (p-1)) (identify F K l q b p)
    (identify F K l q b (p+1))
    (identify_d F K l (sub_add_cancel p 1) q b).symm
    (identify_d F K l (p := p) rfl q b).symm

def rowIso (p : ℤ) :
    ((sequence F K l).page 2).X (p,q) ≅ (applied K G).homology (p+l) :=
  (pageTwo F K l p q).symm ≪≫
    ((first F K l).page 1).homologyIsoSc' (p-1,q) (p,q) (p+1,q)
      (ComplexShape.prev_eq' _ (step_rel (sub_add_cancel p 1) q))
      (ComplexShape.next_eq' _ (step_rel (p := p) rfl q)) ≪≫
    ShortComplex.homologyMapIso (triple F K l q b p) ≪≫
    ((applied K G).homologyIsoSc' (p-1+l) (p+l) (p+1+l)
      (ComplexShape.prev_eq' _ (show (ComplexShape.up ℤ).Rel (p-1+l) (p+l) from
        (show p-1+l+1 = p+l by omega)))
      (ComplexShape.next_eq' _ (show (ComplexShape.up ℤ).Rel (p+l) (p+1+l) from
        (show p+l+1 = p+1+l by omega)))).symm
end Oka.Grauert.Hyper.Terms
