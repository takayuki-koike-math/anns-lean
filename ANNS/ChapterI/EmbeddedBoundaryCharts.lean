module

public import ANNS.ChapterI.ManifoldBoundaryChartStokes
public import ANNS.ChapterI.OrientedTopFormIntegral

/-! # Oriented local half-space parameters for a submanifold with boundary

The domain in the parameter space is open. Its closed half indexes exactly
the part of the submanifold in the ambient open set, in any codimension.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.EmbeddedBoundary
open BoxFormStokes ManifoldExteriorDerivative ManifoldSimplexCurrents

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] {n : ℕ} {Y : Set M}

/-- Parametrizations of the half-space slice of a submanifold in an ambient
open set. The maps extend smoothly to open sets for differentiation. Neither
extension needs to be proper. The sign allows either endpoint in dimension one. -/
structure Patch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (Y : Set M) (n : ℕ) where
  ambient : Set M
  domain : Set (Model n)
  open_ambient : IsOpen ambient
  open_domain : IsOpen domain
  param : Model n → M
  coord : M → Model n
  smooth : ContMDiffOn 𝓘(ℝ,Model n) 𝓘(ℝ,E) ∞ param domain
  inverse_smooth : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,Model n) ∞ coord ambient
  maps : MapsTo param (domain ∩ halfSpace 0) (Y ∩ ambient)
  inverse_maps : MapsTo coord (Y ∩ ambient) (domain ∩ halfSpace 0)
  param_coord : LeftInvOn param coord (Y ∩ ambient)
  coord_param : LeftInvOn coord param (domain ∩ halfSpace 0)
  sign : ℝ
  unit_sign : |sign| = 1

namespace Patch

variable (P Q : Patch E Y n)

def slice : Set (Model n) := P.domain ∩ halfSpace 0

theorem measurable_slice : MeasurableSet P.slice :=
  P.open_domain.measurableSet.inter (measurableSet_halfSpace _)

def overlap : Set (Model n) := P.slice ∩ P.param ⁻¹' Q.ambient

def change : Model n → Model n := Q.coord ∘ P.param

/-- The transition carries the chosen orientations into each other. -/
def Agrees : Prop := ∀ x ∈ P.overlap Q,
  P.sign * (fderiv ℝ (P.change Q) x).det =
    |(fderiv ℝ (P.change Q) x).det| * Q.sign

theorem overlap_open :
    IsOpen (P.domain ∩ P.param ⁻¹' Q.ambient) :=
  isOpen_iff_mem_nhds.mpr fun _ h ↦ inter_mem (P.open_domain.mem_nhds h.1)
    ((P.smooth.continuousOn.continuousAt (P.open_domain.mem_nhds h.1)).preimage_mem_nhds
      (Q.open_ambient.mem_nhds h.2))

theorem overlap_eq :
    P.overlap Q = halfSpace 0 ∩ (P.domain ∩ P.param ⁻¹' Q.ambient) := by
  ext x
  exact ⟨fun h ↦ ⟨h.1.2,h.1.1,h.2⟩,fun h ↦ ⟨⟨h.2.1,h.1⟩,h.2.2⟩⟩

theorem measurable_overlap : MeasurableSet (P.overlap Q) := by
  rw [overlap_eq]
  exact (measurableSet_halfSpace _).inter (P.overlap_open Q).measurableSet

theorem change_param {x : Model n} (hx : x ∈ P.overlap Q) :
    Q.param (P.change Q x) = P.param x :=
  Q.param_coord ⟨(P.maps hx.1).1,hx.2⟩

theorem change_maps : MapsTo (P.change Q) (P.overlap Q) (Q.overlap P) := by
  intro x hx
  refine ⟨Q.inverse_maps ⟨(P.maps hx.1).1,hx.2⟩,?_⟩
  change Q.param (P.change Q x) ∈ P.ambient
  rw [P.change_param Q hx]
  exact (P.maps hx.1).2

theorem change_left : LeftInvOn (Q.change P) (P.change Q) (P.overlap Q) := by
  intro x hx
  change P.coord (Q.param (P.change Q x))=x
  rw [P.change_param Q hx,P.coord_param hx.1]

theorem image_change : P.change Q '' P.overlap Q=Q.overlap P := by
  refine Subset.antisymm (P.change_maps Q).image_subset ?_
  exact fun y hy ↦ ⟨Q.change P y,Q.change_maps P hy,Q.change_left P hy⟩

theorem change_smooth : ContDiffOn ℝ ∞ (P.change Q) (P.domain ∩ P.param ⁻¹' Q.ambient) :=
  contMDiffOn_iff_contDiffOn.mp
    (Q.inverse_smooth.comp (P.smooth.mono inter_subset_left) (fun _ h ↦ h.2))

theorem change_diff {x : Model n} (hx : x ∈ P.overlap Q) :
    DifferentiableAt ℝ (P.change Q) x :=
  ((P.change_smooth Q).differentiableOn (by simp)).differentiableAt
    ((P.overlap_open Q).mem_nhds ⟨hx.1.1,hx.2⟩)

end Patch

end ANNS.EmbeddedBoundary
