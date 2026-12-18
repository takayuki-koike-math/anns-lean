module

public import Oka.CohomologyRowNaturality

/-! Comparison on homology induced by a comparison of complexes, natural for a given commuting square. -/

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

def induced (F : C ⥤ D) [F.PreservesZeroMorphisms] (K : HomologicalComplex C c)
    (a : (F.mapHomologicalComplex c).obj K ≅ U) (r : ι)
    [F.PreservesLeftHomologyOf (K.sc r)] : F.obj (K.homology r) ≅ U.homology r :=
  homologyPull F K r ≪≫ homologyMapIso a r

theorem induced_natural (F : C ⥤ D) [F.PreservesZeroMorphisms]
    (v : K ⟶ L) (w : U ⟶ V)
    (a : (F.mapHomologicalComplex c).obj K ≅ U)
    (b : (F.mapHomologicalComplex c).obj L ≅ V)
    (e : (F.mapHomologicalComplex c).map v ≫ b.hom = a.hom ≫ w)
    (r : ι) [F.PreservesLeftHomologyOf (K.sc r)] [F.PreservesLeftHomologyOf (L.sc r)] :
    F.map (homologyMap v r) ≫ (induced F L b r).hom =
      (induced F K a r).hom ≫ homologyMap w r := by
  rw [induced,induced,Iso.trans_hom,Iso.trans_hom,← Category.assoc,homologyPull_natural,
    Category.assoc,homology_square _ _ a b e,Category.assoc]
end Oka.Grauert.AnalyticSpace.Cohomology.Row
