module

public import Oka.CohomologyRowInducedRank

/-! Constructible quasi-isomorphism tests for all fibre cohomology rows. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.Cohomology.Row
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 86000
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

theorem fibre_iso_iff (t : ProperTerms f K) (l : ProperTerms f L)
    (v : K ⟶ L) (y : Y) (r : ι) (q : ℕ) :
    IsIso (fibreHomology f v r q y) ↔
      ranks f v y r q = profile f K y r q ∧ ranks f v y r q = profile f L y r q := by
  let _ := t.finite_homology y r q
  let _ := l.finite_homology y r q
  rw [profile_eq,profile_eq]
  exact Block.isIso_test (fibreHomology f v r q y)

theorem fibre_quasi_iff (t : ProperTerms f K) (l : ProperTerms f L)
    (v : K ⟶ L) (y : Y) (q : ℕ) :
    QuasiIso (fibreMap f v q y) ↔ ∀ r,
      ranks f v y r q = profile f K y r q ∧ ranks f v y r q = profile f L y r q :=
  (quasiIso_iff (fibreMap f v q y)).trans (forall_congr' fun r =>
    (quasiIsoAt_iff_isIso_homologyMap (fibreMap f v q y) r).trans (fibre_iso_iff t l v y r q))

theorem quasi_stratified (t : ProperTerms f K) (l : ProperTerms f L) (v : K ⟶ L) :
    Stratified Y (fun y => {q | QuasiIso (fibreMap f v q y)}) := by
  have e : (fun y => {q | QuasiIso (fibreMap f v q y)}) =
      fun y => {q | ∀ r, ranks f v y r q = profile f K y r q ∧
        ranks f v y r q = profile f L y r q} :=
    funext fun y => Set.ext fun q => fibre_quasi_iff t l v y q
  rw [e]
  exact (ranks_stratified t l v).combine (t.stratified.pair l.stratified)
    (fun a b => {q | ∀ r, a r q = b.1 r q ∧ a r q = b.2 r q})
end Oka.Grauert.AnalyticSpace.Cohomology.Row
