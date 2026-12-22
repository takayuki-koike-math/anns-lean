module

public import ANNS.ChapterIII.PerezBoundary
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! # ANNS III.3.29–30. Pushforward of limits on radii

The ambient space is metrizable and the target of the boundary values is
the frontier with its subspace Borel structure.  The pushforward is
independent of how the boundary map was filled in at exceptional points.
-/

@[expose] public section
noncomputable section

open Set Filter TopologicalSpace MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [MeasurableSpace Y] {ν : Measure Y} {K : Set X}
    {a : ℕ → Y → X} {p q : Y → frontier K}

/-- The exceptional values in III.3.29 do not affect the measure. -/
theorem radial_map_unique [T2Space X]
    (hp : ∀ᵐ y ∂ν, Tendsto (fun i => a i y) atTop (𝓝 (p y).val))
    (hq : ∀ᵐ y ∂ν, Tendsto (fun i => a i y) atTop (𝓝 (q y).val)) :
    ν.map p = ν.map q := by
  apply Measure.map_congr
  filter_upwards [hp, hq] with y h₁ h₂
  exact Subtype.ext (tendsto_nhds_unique h₁ h₂)

variable [PseudoMetrizableSpace X] [BorelSpace X]

/-- The radial limits can be taken in the ambient space, even though the
limit values lie on the frontier and the approximating maps do not. -/
theorem radial_aemeasurable (ha : ∀ i, AEMeasurable (a i) ν)
    (hp : ∀ᵐ y ∂ν, Tendsto (fun i => a i y) atTop (𝓝 (p y).val)) :
    AEMeasurable p ν := by
  apply (MeasurableEmbedding.subtypeVal isClosed_frontier.measurableSet).aemeasurable_comp_iff.mp
  exact aemeasurable_of_tendsto_metrizable_ae atTop ha hp

theorem radial_probability [IsProbabilityMeasure ν] (ha : ∀ i, AEMeasurable (a i) ν)
    (hp : ∀ᵐ y ∂ν, Tendsto (fun i => a i y) atTop (𝓝 (p y).val)) :
    IsProbabilityMeasure (ν.map p) :=
  (Measure.isProbabilityMeasure_map_iff (radial_aemeasurable ha hp)).2 inferInstance

theorem radial_measure_apply (ha : ∀ i, AEMeasurable (a i) ν)
    (hp : ∀ᵐ y ∂ν, Tendsto (fun i => a i y) atTop (𝓝 (p y).val))
    {A : Set (frontier K)} (hA : MeasurableSet A) :
    ν.map p A = ν (p ⁻¹' A) :=
  Measure.map_apply_of_aemeasurable (radial_aemeasurable ha hp) hA

/-- Use the a.e. boundary limit statement twice. Here `approaches y s`
expresses admissible approach to y, for example through an exterior
nontangential region. The transformed radii need only qualify almost
everywhere, since the circle dynamics preserves the null class. -/
theorem dense_boundary_of_approach [T2Space X] [SecondCountableTopology X]
    [IsProbabilityMeasure ν] [Measure.IsOpenPosMeasure (ν.map p)]
    (f : OpenPartialHomeomorph X X) (hc : IsClosed K) (hs : K ⊆ f.source) (hi : f '' K = K)
    {g : Y → Y} (he : QuasiErgodic g ν) {W : Type*} (h : W → X) (G : W → W)
    (r : Y → ℕ → W) (approaches : Y → (ℕ → W) → Prop)
    (hmeas : ∀ i, AEMeasurable (fun y => h (r y i)) ν)
    (hlim : ∀ᵐ y ∂ν, ∀ s, approaches y s →
      Tendsto (fun i => h (s i)) atTop (𝓝 (p y).val))
    (hr : ∀ᵐ y ∂ν, approaches y (r y))
    (hg : ∀ᵐ y ∂ν, approaches (g y) (fun i => G (r y i)))
    (hconj : ∀ᵐ y ∂ν, ∀ᶠ i in atTop, h (G (r y i)) = f (h (r y i))) :
    Dense (denseOrbits (boundaryMap f hc hs hi)) ∧
    IsGδ (denseOrbits (boundaryMap f hc hs hi)) ∧
    ν.map p (denseOrbits (boundaryMap f hc hs hi)) = 1 := by
  have h₁ : ∀ᵐ y ∂ν, Tendsto (fun i => h (r y i)) atTop (𝓝 (p y).val) := by
    filter_upwards [hlim, hr] with y hy hy' using hy _ hy'
  have h₂ : ∀ᵐ y ∂ν, Tendsto (fun i => h (G (r y i))) atTop (𝓝 (p (g y)).val) := by
    filter_upwards [he.toQuasiMeasurePreserving.ae hlim, hg] with y hy hy' using hy _ hy'
  exact dense_boundary_of_limits f hc hs hi h G r he
    (radial_aemeasurable hmeas h₁) h₁ h₂ hconj

end ANNS.ChapterIII.Dynamics.Perez
