module

public import ANNS.ChapterIII.KazamaPotentialPatching
public import ANNS.ChapterIII.KazamaPluriCriterion

/-! # ANNS III.2.203. Exact smooth (1,1)-forms on the punctured suspension -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1460000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.Punctured

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) (hu : ‖u‖ = 1) {x y : ℂ × ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
variable {W L : Opens (Total A hu)}
variable (c : Circular U)
open ANNS.ChapterIII.Coherence
attribute [local instance] sheafModule
open OpenModel
set_option maxRecDepth 5700

open Potentials
open HolBundle.Presentation.Dolbeault.ScalarForms.Smooth

theorem potential_iff_pluri :
    Potential (model A hu) ↔ ∀ s : (model A hu).Ring (PQ A hu), PluriDifference A hu s := by
  let := (model A hu).locallyCompact
  have hv := two_vanish A hu 1 Nat.one_pos
  exact two_open_criterion (restricted_pure A hu starPlane) (cover A hu) hv.1 hv.2.1

theorem potential_of_bound (d : Bound u) : Potential (model A hu) :=
  (potential_iff_pluri A hu).mpr (pluri_of_bound A hu d)

theorem potential_iff_bound (k : Nonresonant u) :
    Potential (model A hu) ↔ Bound u :=
  (potential_iff_pluri A hu).trans (pluri_iff_bound A hu k)

theorem no_potential (k : Nonresonant u) (d : ¬ Bound u) :
    ∃ w : Sections (model A hu) ⊤ 1 1, Exact w ∧
      ∀ f : Sections (model A hu) ⊤ 0 0, w ≠ hessian f := by
  have h := mt (potential_iff_bound A hu k).mp d
  unfold Potential at h
  push Not at h
  exact h

theorem phase_criterion {θ : ℝ} (h : Irrational θ) :
    (∀ w : Sections (model A (phase_norm θ)) ⊤ 1 1, Exact w →
      ∃ f : Sections (model A (phase_norm θ)) ⊤ 0 0, w = hessian f) ↔ Bound (phase θ) :=
  potential_iff_bound A (phase_norm θ) (regular h)

end ANNS.ChapterIII.Kazama.Suspension.Punctured
