module

public import ANNS.ChapterIII.CycleSource
public import ANNS.ChapterIII.ClosedGermDimension
public import ANNS.ChapterIII.BranchRemainder
public import ANNS.ChapterIII.SmoothContainment

/-! # ANNS III.2.96. Strict dimension drop for the singular subspace in the reducible case. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Branches
variable {P Q : SetGerm R x}

/-- A nowhere dense analytic subset cannot contain any whole branch, even
when the ambient space is reducible. -/
theorem branch_outside (h : IsComplexSpace R) (hd : Dense Aᶜ)
    (hc : Branches.Component R x ⊤ P) : ¬ P ≤ setGerm R x A := by
  obtain ⟨E,F,he,_,hf,_,hn,hu⟩ := hc.representatives h
  intro hi
  have hs := set_le.mp (he.le.trans hi)
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (inter_mem hu hs)
  apply hn
  refine set_le.mpr ((ho.eventually_mem hx).mono fun y hy _ => ?_)
  by_contra hyf
  obtain ⟨z,hz,hz'⟩ := ((mem_closure_iff_frequently.mp (hd y)).and_eventually
    ((ho.eventually_mem hy).and (hf.isOpen_compl.eventually_mem hyf))).exists
  obtain ⟨hz₁,hz₂⟩ := hv hz'.1
  exact hz (hz₂ (hz₁.resolve_right hz'.2))

/-- The dimension drop is measured on a prime branch of the ambient space. -/
theorem branch_drop (h : IsComplexSpace R) (hd : Dense Aᶜ)
    (hi : Branches.Irreducible R x P) (hs : P ≤ setGerm R x A) :
    ofGerm R x P + 1 ≤ localDim R x := by
  obtain ⟨Q,hq,he⟩ := exists_component h (analytic_top h x) hi le_top
  have hc := (mem_components h (analytic_top h x)).mp hq
  have hp := hc.1.prime h
  have hl : germIdeal R x Q < germIdeal R x P :=
    lt_of_le_not_ge (germ_antitone _ he) (fun hle =>
      branch_outside h hd hc (((reverse h hi.1).mpr hle).trans hs))
  exact (Jacobian.dimension_drop hl).trans (ringKrullDim_quotient_le _)

theorem closed_drop (h : IsComplexSpace R) (ha : AnalyticSubset R A) (hd : Dense Aᶜ)
    (y : (subspace R A).space) :
    localDim (subspace R A) y + 1 ≤ localDim R y.val := by
  let J := vanishing R A
  have hJ := (canonical h ha).2.1
  obtain ⟨P,hp,he⟩ := (component_max hJ y).1
  obtain ⟨E,rfl⟩ := representative P
  have hi := closed_irreducible J y E h hJ (theorem_2_163 h ha).1 hp.1
  have hs : J.j '' E ⊆ A := (image_subset_range _ _).trans
    (J.inclusion_range.trans (support_vanishing ha)).le
  have hh := branch_drop h hd hi (set_le.mpr (Eventually.of_forall fun _ hz => hs hz))
  rw [closed_dimension J y E,he] at hh
  exact hh

theorem singular_drop (h : IsComplexSpace R) (hr : Reduced R)
    (y : (subspace R (singular R)).space) :
    localDim (subspace R (singular R)) y + 1 ≤ localDim R y.val :=
  closed_drop h (SingularLocus.analytic h) (dense_outside h hr) y

end ANNS.ChapterIII.RegularIntegration
