module

public import Oka.ProjectiveFamilyDimension
public import Oka.CurveSupportCriterion

/-! Higher direct images of the structure sheaf vanish in the relative projective line. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein ProjectiveLine
open scoped Oka.Grauert.ProjectiveLine
open Curve
local instance : LocallyCompactSpace LineSupport.Line := isClosed_univ.locallyCompactSpace


open Cartan Serre

abbrev basicRow (p : Base) :=
  ShortComplex.mk (Parameter.times (unthick A) structureModule (z p)) (restrictTo p)
    (by
      ext U
      exact restrict_zero (U := U.unop) p 1)

theorem basic_exact (p : Base) : (basicRow p).ShortExact := by
  refine ShortComplex.ShortExact.mk' ?_ (regular p) (epi_of_lifts (restrictTo p) ?_)
  · apply (Transfer.exact_iff _).mpr
    intro U s h
    have he : pull (sliceMap p).ringMap U s = 0 := h
    exact project_division _ ((vanishes_iff _).mp he)
  · intro U t x hx
    exact extend_section (p := p) (U := U) t x hx

def basicIso (p : Base) :
    Parameter.fibre family structureModule (plane.parameter p) ≅ along p O.unit :=
  CokernelProduct.quotientIso (basic_exact p)

theorem structure_number (p : Base) (q : ℕ) :
    numbers plane family structureModule q p = sphereDim O.unit q := by
  have he : (pull family.σ ⊤).comp plane.atlas.scalars = totalAtlas.scalars :=
    projection.scalars totalAtlas plane.atlas
  unfold numbers Parameter.hdim
  rw [he]
  exact (totalIso (basicIso p) q).trans (along_dim p O.unit q)

theorem structure_zero (q : ℕ) :
    IsZero (Parameter.image family structureModule (q+1)) := by
  apply Curve.vanishing plane family structureModule _ totalAtlas regular
    (properSupport_of_proper proper _) totalAtlas.coherent
  intro p
  rw [structure_number]
  let _ := complexModule sphere_atlas.scalars O.unit (q+1)
  have := ProjectiveLine.finite sphere_atlas.coherent (q+1)
  apply Module.finrank_zero_iff.mpr
  cases q with
  | zero => exact h1_structure
  | succ n => exact ProjectiveLine.vanishing sphere_atlas.coherent n

end Oka.Grauert.ProjectiveFamily
