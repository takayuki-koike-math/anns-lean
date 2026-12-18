module

public import Oka.CohomologyRowAdjacent

/-! Joint constructibility for the homology in every bidegree in the complex of fibre cohomology groups. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 290000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive

abbrev direct (j : W ⟶ X) (g : W ⟶ Z)
    (K : HomologicalComplex (SheafOfModules.{0} X.R) c) (q : ℕ) :=
  ((pull j ⋙ image g q).mapHomologicalComplex c).obj K

abbrev fibre (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (q : ℕ) (y : Y) := ((functor f q y).mapHomologicalComplex c).obj K

def profile (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (y : Y) (r : ι) (q : ℕ) : ℕ :=
  homologyDimension f (K.sc r) y q

theorem profile_eq (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (y : Y) (r : ι) (q : ℕ) :
    profile f K y r q = Module.finrank ℂ ↥((fibre f K q y).homology r) := rfl

theorem ProperTerms.profile_off (t : ProperTerms f K) (r : ι)
    (e : y ∉ projected f (K.X r)) (q : ℕ) :
    profile f K y r q = 0 := by
  unfold profile
  have a := FibreMap.homology_balance (K.sc r) (t.proper r) (t.coherent r) y q
  have b := (nullity (K.sc r).g (t.proper r) (t.coherent r) y q).trans
    (Generic.zero_off (t.proper r) (t.coherent r) e q)
  exact (Nat.eq_zero_of_add_eq_zero_right (a.trans (Nat.eq_zero_of_add_eq_zero_left b)))

theorem ProperTerms.stratified (t : ProperTerms f K) : Stratified Y (profile f K) := by
  apply Stratified.locally_finite (J := fun r y => profile f K y r) _ t.locally_finite
  · intro r x y a b
    exact funext fun q => (t.profile_off r a q).trans (t.profile_off r b q).symm
  · intro r
    exact homology_stratified (K.sc r) (t.proper (c.prev r)) (t.coherent (c.prev r))
      (t.proper r) (t.coherent r) (t.proper (c.next r)) (t.coherent (c.next r))
end Oka.Grauert.AnalyticSpace.Cohomology.Row
