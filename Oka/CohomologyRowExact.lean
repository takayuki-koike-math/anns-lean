module

public import Oka.CohomologyRowHomology

/-! All degrees of a row over nonempty test spaces are detected on a single original fibre. -/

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

theorem ProperTerms.zero_iff (t : ProperTerms f K) (r : ι) (q : ℕ) (y : Y) :
    profile f K y r q = 0 ↔ (fibre f K q y).ExactAt r :=
  homology_zero (K.sc r) (t.proper r) (t.coherent r) y q

theorem ProperTerms.exact_stratified (t : ProperTerms f K) :
    Stratified Y (fun y => {p : ι × ℕ | (fibre f K p.2 y).ExactAt p.1}) := by
  have e : (fun y => {p : ι × ℕ | (fibre f K p.2 y).ExactAt p.1}) =
      fun y => {p : ι × ℕ | profile f K y p.1 p.2 = 0} :=
    funext fun y => Set.ext fun p => (t.zero_iff p.1 p.2 y).symm
  rw [e]
  exact t.stratified.map fun l => {p : ι × ℕ | l p.1 p.2 = 0}

variable (u : Adapted f K k) (s : IsPullback j g f k) (o : IsPullback a b f (i ≫ k))
include u s

theorem Adapted.profile_constant [PreconnectedSpace Z] (z w : Z) :
    profile f K (k.base z) = profile f K (k.base w) := by
  funext r q
  rw [← u.rank s,← u.rank s]
  exact (u.free s r q).locally_constant.apply_eq_of_preconnectedSpace z w

include o

theorem Adapted.one_fibre [PreconnectedSpace Z] [Nonempty D] (z : Z) (r : ι) (q : ℕ) :
    (direct a b K q).ExactAt r ↔ (fibre f K q (k.base z)).ExactAt r := by
  have e (w : Z) : (fibre f K q (k.base w)).ExactAt r ↔ (fibre f K q (k.base z)).ExactAt r := by
    rw [← u.terms.zero_iff,← u.terms.zero_iff,u.profile_constant s w z]
  obtain ⟨y⟩ := (inferInstance : Nonempty D)
  rw [u.exact_iff s o]
  exact ⟨fun h => (e _).mp (h y),fun h _ => (e _).mpr h⟩

theorem Adapted.acyclic [PreconnectedSpace Z] [Nonempty D] (z : Z) (q : ℕ) :
    (direct a b K q).Acyclic ↔ (fibre f K q (k.base z)).Acyclic := by
  rw [HomologicalComplex.acyclic_iff,HomologicalComplex.acyclic_iff]
  exact forall_congr' fun r => u.one_fibre s o z r q
end Oka.Grauert.AnalyticSpace.Cohomology.Row
