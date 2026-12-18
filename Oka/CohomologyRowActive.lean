module

public import Oka.CohomologyRowStrata
public import Oka.GenericCohomologyBounds

/-! Only finitely many term and cohomology bidegrees occur over a compact set. -/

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

def active (f : X ⟶ Y) (K : HomologicalComplex (SheafOfModules.{0} X.R) c)
    (y : Y) : Set (ι × ℕ) :=
  {p | dimension f (K.X p.1) p.2 y ≠ 0}

theorem ProperTerms.active_stratified (t : ProperTerms f K) : Stratified Y (active f K) :=
  (family_stratified t.proper t.coherent t.locally_finite).map
    (fun v => {p : ι × ℕ | v p.1 p.2 ≠ 0})

theorem ProperTerms.active_compact (t : ProperTerms f K) {B : Set Y} (h : IsCompact B) :
    (⋃ y ∈ B, active f K y).Finite := by
  choose d w using fun r => compact_high (t.proper r) (t.coherent r) h
  have e := t.locally_finite.finite_nonempty_inter_compact h
  refine (e.biUnion (t := fun r => (fun q => (r,q)) '' Iio (d r))
    (fun r _ => (finite_Iio _).image _)).subset ?_
  intro p v
  obtain ⟨y,b,l⟩ := mem_iUnion₂.mp v
  change dimension f (K.X p.1) p.2 y ≠ 0 at l
  have a : y ∈ projected f (K.X p.1) := by
    by_contra z
    exact l (Generic.zero_off (t.proper _) (t.coherent _) z _)
  exact mem_iUnion₂.mpr ⟨p.1,⟨y,a,b⟩,p.2,lt_of_not_ge (fun k => l (w p.1 y b _ k)),rfl⟩

theorem ProperTerms.active_finite (t : ProperTerms f K) (y : Y) : (active f K y).Finite :=
  (t.active_compact (isCompact_singleton (x := y))).subset
    fun _ m => mem_iUnion₂.mpr ⟨y,rfl,m⟩

theorem Adapted.constant [PreconnectedSpace Z] (u : Adapted f K k) (z w : Z) :
    active f K (k.base z) = active f K (k.base w) := by
  ext p
  exact not_congr (iff_of_eq (congrArg (· = 0) (congrFun (OnBase.constant
    (u.terms.proper _) (u.terms.coherent _) (u.term p.1) z w) p.2)))
end Oka.Grauert.AnalyticSpace.Cohomology.Row
