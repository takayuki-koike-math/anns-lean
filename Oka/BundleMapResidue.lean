module

public import Oka.BundleMapHomologyRank
public import Oka.FibreCohomologyDiagram

/-! The exact complex-vector-space stalk functor and the right exact fibre functor. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.BundleMap
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 330000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Tensor StalkRing LocalRank RegularSequence CategoryTheory.Limits Cohomology.FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ W} {b : T ⟶ D} {i : D ⟶ Z}
variable {M N : SheafOfModules.{0} X.R} {P Q A B : SheafOfModules.{0} Y.R}
variable {x : X} {y : Y} {z : Z} {q n r : ℕ}
attribute [local instance] StalkModule.structureAt Projection.pull_additive
variable {C : ShortComplex (SheafOfModules.{0} Y.R)}
variable {v : P ⟶ Q} {w : A ⟶ B}

def vectorStalk (y : Y) : SheafOfModules.{0} Y.R ⥤ ModuleCat.{0} ℂ where
  obj P := ModuleCat.of ℂ (G Y.scalars P y)
  map u := ModuleCat.ofHom (morph Y.scalars y u)
  map_id _ := ModuleCat.hom_ext (LinearMap.ext (fun x => ComplexStalk.id Y.scalars x))
  map_comp u v := ModuleCat.hom_ext (LinearMap.ext (fun x => ComplexStalk.comp Y.scalars u v x))

instance (y : Y) : (vectorStalk y).Additive where
  map_add {_ _ u v} :=
    ModuleCat.hom_ext (LinearMap.ext (fun x => Perfect.morph_plus Y.scalars y u v x))

instance (y : Y) : (vectorStalk y).PreservesHomology := by
  apply ((vectorStalk y).exact_tfae.out 2 3).mp
  intro S h
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact (LinearMap.exact_iff.mp (ComplexStalk.exact Y.scalars y h)).symm

def residueToStalk (y : Y) : residueFunctor y ≅ pull (pointIn y) ⋙ vectorStalk star :=
  NatIso.ofComponents (fun P => (residueEquiv (pointIn y) star P).toModuleIso)
    (by
      intro P Q u
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact onResidue_apply u y x)

instance (y : Y) : PreservesFiniteColimits (residueFunctor y) :=
  let _ := Functor.preservesFiniteColimits_of_preservesHomology (vectorStalk star)
  preservesFiniteColimits_of_natIso (residueToStalk y).symm
end Oka.Grauert.AnalyticSpace.BundleMap
