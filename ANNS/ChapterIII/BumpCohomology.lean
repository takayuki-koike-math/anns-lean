module

public import ANNS.ChapterIII.BumpFinite
public import ANNS.ChapterIII.BumpDerived
public import ANNS.ChapterIII.BumpOpenLeray
public import ANNS.ChapterIII.CoherentCechFiniteness

/-! # ANNS III.2.159/160/175. Bumping and II.3.61 on an open set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Stein Oka.Grauert.AnalyticSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open CartanSerre
variable {U V W : Opens R.space}
variable {M : SheafOfModules.{0} (structureSheaf R)}
variable (h : IsComplexSpace R) (m : Coherent M)

abbrev coeff (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) :
    SheafOfModules.{0} (structureSheaf (R.restrict U)) :=
  Open.restrict U M

abbrev H (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) (q : ℕ) :=
  cohomology (R.restrict U) (coeff M U) q

abbrev scalars (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) (q : ℕ) :
    Module ℂ (H M U q) :=
  scalarModule (coeff M U) (R.restrict U).scalar q

abbrev topology (M : SheafOfModules.{0} (structureSheaf R)) (U : Opens R.space) (q : ℕ) :
    TopologicalSpace (H M U q) :=
  CartanSerre.topology (coeff M U) q

abbrev restriction (M : SheafOfModules.{0} (structureSheaf R)) (i : U ≤ V) (q : ℕ) :
    H M V q →+ H M U q :=
  restrictDerived (X := OkaSpace.analytic h) M i q

include m in
theorem surjective (w : Bumped (ThickModel.functions h) U W) {q : ℕ} (p : 0 < q) :
    Function.Surjective (restriction h M w.le q) :=
  w.surjective_derived (X := OkaSpace.analytic h) ((coherent_iff_oka M).mp m) p

include m in
theorem bijective (w : Bumped (ThickModel.functions h) U W) {q : ℕ} (p : 1 < q) :
    Function.Bijective (restriction h M w.le q) :=
  w.bijective_derived (X := OkaSpace.analytic h) ((coherent_iff_oka M).mp m) p

include m in
/-- All coherent coefficients on a neighbourhood of the closure. We can
    take that neighbourhood as ambient space, with nilpotents allowed. -/
theorem finite_hausdorff (l : LocallyStein (ThickModel.functions h) U)
    (k : IsCompact (closure (U : Set R.space))) (i : closure (U : Set R.space) ⊆ W)
    (w : Bumped (ThickModel.functions h) U W) {q : ℕ} (p : 0 < q) :
    let _ := scalars M U q
    let _ := topology M U q
    FiniteDimensional ℂ (H M U q) ∧ T2Space (H M U q) := by
  let _ := CoherentCech.models h m
  exact Bumping.finite (X := OkaSpace.analytic h) M l k i w p

theorem locally_free (f : Modules.FiniteLocallyFree (X := R.space.toRingedSpace) M)
    (l : LocallyStein (ThickModel.functions h) U)
    (k : IsCompact (closure (U : Set R.space))) (i : closure (U : Set R.space) ⊆ W)
    (w : Bumped (ThickModel.functions h) U W) {q : ℕ} (p : 0 < q) :
    let _ := scalars M U q
    let _ := topology M U q
    FiniteDimensional ℂ (H M U q) ∧ T2Space (H M U q) :=
  finite_hausdorff h (coherent_of_finite_locally_free (S := R.space.toRingedSpace) h.coherent f)
    l k i w p

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump
