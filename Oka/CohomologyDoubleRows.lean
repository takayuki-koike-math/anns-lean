module

public import Oka.CohomologyDoubleStrata

/-! Take fibre cohomology or higher direct images termwise, then homology in the inner direction. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Double
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 90000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Row
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {τ : Type} {d : ComplexShape τ}
variable {A B : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

abbrev higher (j : W ⟶ X) (g : W ⟶ Z) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d)
    (r : ι) (q : ℕ) :=
  ((((pull j ⋙ image g q).mapHomologicalComplex c) ⋙
    homologyFunctor _ c r).mapHomologicalComplex d).obj A

abbrev vector (f : X ⟶ Y) (A : HomologicalComplex (HomologicalComplex (SheafOfModules.{0} X.R) c) d)
    (r : ι) (q : ℕ) (y : Y) :=
  ((((functor f q y).mapHomologicalComplex c) ⋙
    homologyFunctor _ c r).mapHomologicalComplex d).obj A

theorem Good.differentials (u : Good f A k) (s : IsPullback j g f k) (p : τ) (r : ι) (q : ℕ) :
    ConstantRank (Y := Z) ((higher j g A r q).sc p).f ∧
      ConstantRank (Y := Z) ((higher j g A r q).sc p).g :=
  ⟨(u.incoming p).constant_rank s r q,(u.outgoing p).constant_rank s r q⟩

theorem Good.free (u : Good f A k) (s : IsPullback j g f k) (p : τ) (r : ι) (q : ℕ) :
    FiniteLocallyFree (Y := Z) ((higher j g A r q).homology p) :=
  BundleMap.free_homology (C := (higher j g A r q).sc p)
    (u.differentials s p r q).1 (u.differentials s p r q).2

theorem finite (t : ProperFamily f A.X) (p : τ) (r : ι) (q : ℕ) (y : Y) :
    FiniteDimensional ℂ ↥((vector f A r q y).homology p) := by
  let _ : FiniteDimensional ℂ ↥((vector f A r q y).sc p).X₂ :=
    (t.term p).finite_homology y r q
  exact Row.Block.finite_homology ((vector f A r q y).sc p)
end Oka.Grauert.AnalyticSpace.Cohomology.Double
