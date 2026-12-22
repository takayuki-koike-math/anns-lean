module

public import ANNS.ChapterIII.NadelScalarSolve

/-! # ANNS III.2.134. Smooth extension by zero of the product with a cutoff -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
open Bidegree Bidegree.WithFrame DisplayProbe
open scoped TensorProduct
variable {U : Opens X} {χ : X → ℝ} {a : P.Inside ⊤}

theorem coords_cut (hχ : A.RealCOn ∞ χ univ)
    (a : P.Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain) :
    ContDiffAt ℝ ∞ ((fun y ↦ (χ y : ℂ)) ∘ a.val.e.symm) z := by
  have h := (Atlas.realC_iff a.val.admitted (a.val.e.map_target hz.1)).mp
    (hχ (a.val.e.symm z) trivial)
  change ContDiffAt ℝ ∞ (χ ∘ a.val.e.symm) (a.val.e (a.val.e.symm z)) at h
  rw [a.val.e.right_inv hz.1] at h
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp z h

theorem coords_section (s : A.Ring U) (a : P.Inside ⊤)
    {z : H a.val.dim} (hz : z ∈ a.val.domain) (hu : a.val.e.symm z ∈ U) :
    AnalyticAt ℂ (Atlas.extend s ∘ a.val.e.symm) z := by
  have h := (Atlas.good_iff a.val.admitted (a.val.e.map_target hz.1)).mp
    (Atlas.extend_good s hu)
  change AnalyticAt ℂ (Atlas.extend s ∘ a.val.e.symm) (a.val.e (a.val.e.symm z)) at h
  rwa [a.val.e.right_inv hz.1] at h

theorem cut_vanish {z : H a.val.dim} (hz : z ∈ a.val.domain)
    (ho : a.val.e.symm z ∉ tsupport χ) (u : X → ℂ) :
    cut χ u ∘ a.val.e.symm =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
  filter_upwards [(a.val.e.continuousAt_symm hz.1).eventually
    (notMem_tsupport_iff_eventuallyEq.mp ho)] with y hy
  simp [cut,show χ (a.val.e.symm y) = 0 from hy]

theorem cut_smooth (P : Presentation A V 1)
    (hχ : A.RealCOn ∞ χ univ) (ht : tsupport χ ⊆ U) (s : A.Ring U) :
    P.SmoothOn ⊤ (cut χ (Atlas.extend s)) := by
  intro a z hz
  by_cases hy : a.val.e.symm z ∈ tsupport χ
  · exact ((coords_cut hχ a hz).mul
      ((coords_section s a hz (ht hy)).contDiffAt.restrict_scalars ℝ)).contDiffWithinAt
  exact (contDiffAt_const.congr_of_eventuallyEq
    (cut_vanish (a := a) hz hy (Atlas.extend s))).contDiffWithinAt

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
