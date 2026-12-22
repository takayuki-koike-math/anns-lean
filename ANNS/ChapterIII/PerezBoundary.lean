module

public import ANNS.ChapterIII.PerezFixedPoint
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! # ANNS III.3.30. The actual boundary action and the limiting conjugacy -/

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {X : Type*} [TopologicalSpace X] {K : Set X} (f : OpenPartialHomeomorph X X)
variable (hc : IsClosed K) (hs : K ⊆ f.source) (hi : f '' K = K)

include hc hs hi in
theorem frontier_image : f '' frontier K = frontier K := by
  have ht : K ⊆ f.target := by
    have h : f '' K ⊆ f.target := by
      rintro _ ⟨y, hy, rfl⟩
      exact f.map_source (hs hy)
    rwa [hi] at h
  have hK : f.IsImage K K := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_self_of_subset_right hs, inter_eq_self_of_subset_right ht, hi]
  have ha := hK.frontier.image_eq
  rwa [inter_eq_self_of_subset_right (hc.frontier_subset.trans hs),
    inter_eq_self_of_subset_right (hc.frontier_subset.trans ht)] at ha

/-- The action on the boundary uses the specified inverse branch. -/
def boundaryMap (hc : IsClosed K) (hs : K ⊆ f.source) (hi : f '' K = K) :
    frontier K ≃ₜ frontier K :=
  f.homeomorphOfImageSubsetSource (hc.frontier_subset.trans hs) (frontier_image f hc hs hi)

theorem boundaryMap_apply (x : frontier K) :
    (boundaryMap f hc hs hi x).val = f x.val := rfl

theorem boundaryMap_symm_apply (x : frontier K) :
    ((boundaryMap f hc hs hi).symm x).val = f.symm x.val := rfl

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {g : Y → Y} {p : Y → frontier K}

/-- Pass the exterior conjugacy to the boundary using the radial limits of h
and the limits along the transformed radii. These are the two applications of
III.3.28. The map h need not extend continuously to the full circle. -/
theorem boundaryMap_ae_of_limits [T2Space X] {W : Type*}
    (h : W → X) (G : W → W) (r : Y → ℕ → W)
    (hr : ∀ᵐ y ∂ν, Tendsto (fun i => h (r y i)) atTop (𝓝 (p y).val))
    (hg : ∀ᵐ y ∂ν, Tendsto (fun i => h (G (r y i))) atTop (𝓝 (p (g y)).val))
    (he : ∀ᵐ y ∂ν, ∀ᶠ i in atTop, h (G (r y i)) = f (h (r y i))) :
    ∀ᵐ y ∂ν, p (g y) = boundaryMap f hc hs hi (p y) := by
  filter_upwards [hr, hg, he] with y hy hy' heq
  apply Subtype.ext
  rw [boundaryMap_apply]
  exact tendsto_nhds_unique (hy'.congr' heq)
    ((f.continuousAt (hs (hc.frontier_subset (p y).property))).tendsto.comp hy)

variable [T2Space X] [SecondCountableTopology X] [MeasurableSpace (frontier K)]
    [OpensMeasurableSpace (frontier K)] [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure (ν.map p)]

/-- Boundary orbit theorem conditional on the analytic and measure inputs.
Use the exterior circle for Y and the normalized exterior map for h. -/
theorem dense_boundary_of_limits {W : Type*} (h : W → X) (G : W → W) (r : Y → ℕ → W)
    (he : QuasiErgodic g ν) (hp : AEMeasurable p ν)
    (hr : ∀ᵐ y ∂ν, Tendsto (fun i => h (r y i)) atTop (𝓝 (p y).val))
    (hg : ∀ᵐ y ∂ν, Tendsto (fun i => h (G (r y i))) atTop (𝓝 (p (g y)).val))
    (hconj : ∀ᵐ y ∂ν, ∀ᶠ i in atTop, h (G (r y i)) = f (h (r y i))) :
    Dense (denseOrbits (boundaryMap f hc hs hi)) ∧
    IsGδ (denseOrbits (boundaryMap f hc hs hi)) ∧
    ν.map p (denseOrbits (boundaryMap f hc hs hi)) = 1 :=
  denseOrbits_of_factor _ he.toPreErgodic hp
    (boundaryMap_ae_of_limits f hc hs hi h G r hr hg hconj)

end ANNS.ChapterIII.Dynamics.Perez
