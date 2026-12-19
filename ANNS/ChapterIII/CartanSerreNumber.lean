module

public import ANNS.ChapterIII.CartanSerreHausdorff

/-! # ANNS III.2.174. Cartan–Serre finiteness in all nonnegative degrees, pp.513–514 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open Oka.Grauert (moduleSupport)
open ThickModel
variable {M : SheafOfModules.{0} (structureSheaf R)}


theorem theorem_2_174 (h : IsComplexSpace R) [CompactSpace R.space] (m : Coherent M)
    (q : ℕ) :
    let _ := scalarModule M R.scalar q
    let _ := topology M q
    FiniteDimensional ℂ (cohomology R M q) ∧ T2Space (cohomology R M q) :=
  finite_hausdorff h m q

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.CartanSerre
