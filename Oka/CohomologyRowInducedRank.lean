module

public import Oka.CohomologyRowUniversal
public import Oka.CohomologyRowFibreRank
public import Oka.CohomologyRowTest

/-! A joint table of the ranks of all induced maps in all bidegrees of a map of complexes. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 68000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkModule BaseChange Constructible ResidueRank BundleMap AnalyticFiltration Generic FibreMap HomologicalComplex Block
open scoped ENat
variable {W X Y Z T D : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {a : T ⟶ X} {b : T ⟶ D} {i : D ⟶ Z}
variable {ι α : Type} {c : ComplexShape ι} {H : Y → α}
variable {K L : HomologicalComplex (SheafOfModules.{0} X.R) c}
variable {x : X} {y : Y} {z : Z} {q : ℕ}
attribute [local instance] Projection.pull_additive Projection.image_additive
variable {v : K ⟶ L}

def ranks (f : X ⟶ Y) (v : K ⟶ L) (y : Y) (r : ι) (q : ℕ) :=
  dimImage (fibreHomology f v r q y)

theorem ProperTerms.finite_homology (t : ProperTerms f K) (y : Y) (r : ι) (q : ℕ) :
    FiniteDimensional ℂ ↥((fibre f K q y).homology r) := by
  have : FiniteDimensional ℂ ↥((fibre f K q y).sc r).X₂ :=
    fibre_finite f (K.X r) q y (t.proper r) (t.coherent r)
  exact Block.finite_homology ((fibre f K q y).sc r)

theorem ranks_le (t : ProperTerms f K) (v : K ⟶ L) (y : Y) (r : ι) (q : ℕ) :
    ranks f v y r q ≤ profile f K y r q := by
  let _ := t.finite_homology y r q
  rw [profile_eq]
  exact (Nat.le_add_right _ _).trans
    (LinearMap.finrank_range_add_finrank_ker (fibreHomology f v r q y).hom).le

private def shortRank {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    (F : C ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] {A B : ShortComplex C}
    (v : A ⟶ B) :=
  dimImage (ShortComplex.homologyMap (F.mapShortComplex.map v))

private def complexRank {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    (F : C ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] {A B : HomologicalComplex C c}
    (v : A ⟶ B) (r : ι) :=
  dimImage (homologyMap ((F.mapHomologicalComplex c).map v) r)

private theorem compare {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]
    (F : C ⥤ ModuleCat.{0} ℂ) [F.PreservesZeroMorphisms] {A B : HomologicalComplex C c}
    (v : A ⟶ B) (r : ι) :
    complexRank F v r = shortRank F ((shortComplexFunctor C c r).map v) := rfl

private theorem shortRank_eq (f : X ⟶ Y)
    {S T : ShortComplex (SheafOfModules.{0} X.R)} (v : S ⟶ T) (y : Y) (q : ℕ) :
    shortRank (functor f q y) v = Block.inducedRank f v y q := rfl

private theorem complexRank_eq (f : X ⟶ Y) (v : K ⟶ L) (y : Y) (r : ι) (q : ℕ) :
    ranks f v y r q = complexRank (functor f q y) v r := rfl

theorem ranks_eq (f : X ⟶ Y) (v : K ⟶ L) (y : Y) (r : ι) :
    ranks f v y r = Block.inducedRank f ((shortComplexFunctor _ c r).map v) y :=
  funext fun q => (complexRank_eq f v y r q).trans
    ((compare (functor f q y) v r).trans (shortRank_eq f _ y q))

private theorem rankAt (t : ProperTerms f K) (l : ProperTerms f L) (v : K ⟶ L) (r : ι) :
    Stratified Y (fun y => ranks f v y r) :=
  (congrArg (Stratified Y) (funext fun y => ranks_eq f v y r)).mpr
    (Block.stratified ((shortComplexFunctor _ c r).map v)
      (t.proper r) (t.coherent r) (t.proper (c.next r)) (t.coherent (c.next r))
      (l.proper (c.prev r)) (l.coherent (c.prev r)) (l.proper r) (l.coherent r))

theorem ranks_stratified (t : ProperTerms f K) (l : ProperTerms f L) (v : K ⟶ L) :
    Stratified Y (ranks f v) := by
  apply Stratified.locally_finite (J := fun r y => ranks f v y r) _ t.locally_finite
  · intro r x y a b
    funext q
    exact (Nat.eq_zero_of_le_zero ((ranks_le t v x r q).trans_eq (t.profile_off r a q))).trans
      (Nat.eq_zero_of_le_zero ((ranks_le t v y r q).trans_eq (t.profile_off r b q))).symm
  · exact rankAt t l v
end Oka.Grauert.AnalyticSpace.Cohomology.Row
