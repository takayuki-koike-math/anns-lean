module

public import Oka.CohomologyRowExact

/-! Naturality on homology under partial preservation and under pointwise invertible comparison maps. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open HomologicalComplex
open scoped ENat
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [Abelian C] [Abelian D]
variable {ι : Type} {c : ComplexShape ι} {K L : HomologicalComplex C c}
variable {U V : HomologicalComplex D c} {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

def homologyPull (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (K : HomologicalComplex C c) (r : ι) [F.PreservesLeftHomologyOf (K.sc r)] :
    F.obj (K.homology r) ≅ ((F.mapHomologicalComplex c).obj K).homology r :=
  ((K.sc r).mapHomologyIso F).symm

theorem homologyPull_natural (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (v : K ⟶ L) (r : ι) [F.PreservesLeftHomologyOf (K.sc r)] [F.PreservesLeftHomologyOf (L.sc r)] :
    F.map (homologyMap v r) ≫ (homologyPull F L r).hom =
      (homologyPull F K r).hom ≫ homologyMap ((F.mapHomologicalComplex c).map v) r :=
  ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor C c r).map v) F

theorem homology_square {P Q : HomologicalComplex C c} (v : K ⟶ L) (w : P ⟶ Q)
    (a : K ≅ P) (b : L ≅ Q) (e : v ≫ b.hom = a.hom ≫ w)
    (r : ι) : homologyMap v r ≫ (homologyMapIso b r).hom =
      (homologyMapIso a r).hom ≫ homologyMap w r := by
  rw [homologyMapIso_hom,homologyMapIso_hom,← homologyMap_comp,← homologyMap_comp,e]

def termIso (α : F ⟶ G) (K : HomologicalComplex C c)
    (u : ∀ r, IsIso (α.app (K.X r))) :
    (F.mapHomologicalComplex c).obj K ≅ (G.mapHomologicalComplex c).obj K :=
  HomologicalComplex.Hom.isoOfComponents (fun r => asIso (α.app (K.X r)))
    (fun r t _ => (α.naturality (K.d r t)).symm)

theorem termIso_natural (α : F ⟶ G) (v : K ⟶ L)
    (u : ∀ r, IsIso (α.app (K.X r))) (w : ∀ r, IsIso (α.app (L.X r))) :
    (F.mapHomologicalComplex c).map v ≫ (termIso α L w).hom =
      (termIso α K u).hom ≫ (G.mapHomologicalComplex c).map v := by
  apply HomologicalComplex.Hom.ext
  funext r
  exact α.naturality (v.f r)
end Oka.Grauert.AnalyticSpace.Cohomology.Row
