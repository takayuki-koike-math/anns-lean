module

public import ANNS.ChapterIII.ContractionFiniteness
public import ANNS.ChapterIII.OkaReducedSpace
public import Oka.LerayModification

/-! # ANNS III.2.181–182. Holomorphic convexity from first cohomology and the equivalence classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Set
open Coherence
variable {R T : LocRingSpC} {x : R.space} {K : Set R.space}
open CartanSerre
open Oka.Grauert.Convexity Oka.Grauert.Leray
open Oka.Stein (Functions)
open scoped Topology
variable (h : IsComplexSpace R) (r : Reduced R)
open Oka.Grauert.Leray (FiniteH FiniteOn)
variable {M : SheafOfModules.{0} (structureSheaf R)} {E : Set T.space}

/-- The degree one global Andreotti–Grauert input of III.2.181, formulated on
    II.3.61, suffices for the analytic contraction criterion. -/
theorem first (d : FiniteDegree R 1) :
    OneConvex (ReducedFunctions.functions h r) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  apply (Oka.Grauert.Leray.first_iff (ReducedFunctions.atlas h r)).mp
  rw [OkaSpace.reduced_scalars h r]
  exact (finite_iff 1).mp d

include h r in
theorem convex (d : FiniteDegree R 1) : HolomorphicallyConvex R :=
  (first h r d).1

include h r in
theorem all_positive (d : FiniteDegree R 1) (q : ℕ) (hq : 0 < q) : FiniteDegree R q := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  have e := (positive_iff (ReducedFunctions.atlas h r)).mpr (first h r d)
  rw [OkaSpace.reduced_scalars h r] at e
  exact (finite_iff q).mpr (e q hq)

/-- The set A_x₀ from III.2.182, using the given sections and values. -/
def equalValues (R : LocRingSpC) (x : R.space) : Set R.space :=
  {y | ∀ s : Sections R.space ⊤, R.value (U := ⊤) ⟨y,trivial⟩ s =
    R.value (U := ⊤) ⟨x,trivial⟩ s}

theorem fibre_eq (x : R.space) :
    Oka.Transfer.Fiber (π (ReducedFunctions.functions h r))
      (point (ReducedFunctions.functions h r) x) = equalValues R x :=
  Set.ext fun y => same (ReducedFunctions.functions h r) y x

include h r in
theorem fibre (d : HolomorphicallyConvex R) (x : R.space) :
    IsCompact (equalValues R x) ∧ AnalyticSubset R (equalValues R x) ∧
      IsConnected (equalValues R x) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  let A := ReducedFunctions.functions h r
  let a := ReducedFunctions.atlas h r
  have u : Convex A := d
  rw [← fibre_eq h r x]
  refine ⟨fibre_compact u _,(ReducedFunctions.analytic_iff h r).mpr ?_,connected u a _⟩
  exact Oka.Grauert.analytic_preimage (Oka.Grauert.Convexity.projection u a)
    ((Oka.Grauert.Convexity.atlas u a).analytic_finite (finite_singleton (point A x)))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Contraction

