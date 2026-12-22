module

public import ANNS.ChapterIII.BumpCohomology
public import ANNS.ChapterIII.ContractionHull

/-! # ANNS III.2.160. The topology for every finite Leray covering -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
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

open Contraction (open_complex)

include m in
theorem coherent (U : Opens R.space) : Coherent (coeff M U) :=
  (coherent_iff_oka (coeff M U)).mpr (Open.coherent U ((coherent_iff_oka M).mp m))

include m in
theorem finite_leray (l : LocallyStein (ThickModel.functions h) U)
    (k : IsCompact (closure (U : Set R.space))) :
    ∃ (J : Type) (_ : Finite J) (B : J → Opens (R.restrict U).space),
      Leray (CoherentCech.sheaf (R := R.restrict U) (coeff M U)) B := by
  let Z := OkaSpace.analytic h
  obtain ⟨P⟩ := stein_cover Z.atlas l k (show closure (U : Set R.space) ⊆
    (⊤ : Opens R.space) from subset_univ _)
  exact ⟨P.I,P.finite,P.trace (X := Z),P.trace_leray (X := Z) ((coherent_iff_oka M).mp m)⟩

variable {J : Type} [Finite J] {B : J → Opens (R.restrict U).space}

/-- The topology of the restricted derived functor agrees with the
    kernel-quotient topology for *every* finite Leray covering. -/
theorem quotient (l : LocallyStein (ThickModel.functions h) U)
    (k : IsCompact (closure (U : Set R.space))) (i : closure (U : Set R.space) ⊆ W)
    (w : Bumped (ThickModel.functions h) U W) {q : ℕ} (p : 0 < q)
    (u : Leray (CoherentCech.sheaf (R := R.restrict U) (coeff M U)) B) :
    let g := open_complex h U
    let a := coherent m U
    let _ := CoherentCech.topology g a B q
    let _ := CoherentCech.cycleTopology g a B q
    let _ := topology M U q
    T2Space (CoherentCech.Classes g a B q) ∧
      Topology.IsQuotientMap (fun x : CoherentCech.Cycles g a B q =>
        CoherentCech.derived g a u q (CoherentCech.classOfCycle g a B q x)) := by
  let _ := CoherentCech.models (open_complex h U) (coherent m U)
  exact (Cech.quotient (X := OkaSpace.analytic (open_complex h U))
    (coeff M U) u q (finite_hausdorff h m l k i w p).1).2

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Bump

