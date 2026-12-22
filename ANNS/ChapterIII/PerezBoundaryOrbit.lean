module

public import ANNS.ChapterIII.PerezApproachZero
public import ANNS.ChapterIII.PerezAngularImage

/-! # ANNS III.3.29–30. From non-tangential limits to the boundary-orbit conclusion -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h f : OpenPartialHomeomorph ℂ ℂ} {ν : Measure Circle}
    {p : Circle → frontier K} {G H : ℂ → ℂ} {g : Circle ≃ₜ Circle}

/-- Exterior harmonic measure in the second formulation of III.3.29, with
p the chosen boundary values and ν the normalized angular measure. -/
def harmonicMeasure (ν : Measure Circle) (p : Circle → frontier K) : Measure (frontier K) :=
  ν.map p

/-- Existence of the limits is the analytic input from III.3.28. -/
def BoundaryValues (h : OpenPartialHomeomorph ℂ ℂ) (ν : Measure Circle)
    (p : Circle → frontier K) : Prop :=
  ∀ᵐ y ∂ν, ∀ s, Angular y s → Tendsto (fun i => h (s i)) atTop (𝓝 (p y).val)

theorem boundary_aemeasurable (hh : Exterior K h) (hp : BoundaryValues h ν p) :
    AEMeasurable p ν := by
  apply radial_aemeasurable (a := fun i y => h (radial y i))
    (fun i => (continuous_radial_image hh i).aemeasurable)
  filter_upwards [hp] with y hy using hy _ (radial_angular y)

theorem harmonic_probability [IsProbabilityMeasure ν] (hh : Exterior K h)
    (hp : BoundaryValues h ν p) : IsProbabilityMeasure (harmonicMeasure ν p) :=
  (Measure.isProbabilityMeasure_map_iff (boundary_aemeasurable hh hp)).2 inferInstance

theorem harmonic_apply (hh : Exterior K h) (hp : BoundaryValues h ν p)
    {B : Set (frontier K)} (hb : MeasurableSet B) :
    harmonicMeasure ν p B = ν (p ⁻¹' B) :=
  Measure.map_apply_of_aemeasurable (boundary_aemeasurable hh hp) hb

theorem harmonic_unique {q : Circle → frontier K}
    (hp : BoundaryValues h ν p) (hq : BoundaryValues h ν q) :
    harmonicMeasure ν p = harmonicMeasure ν q := by
  apply Measure.map_congr
  filter_upwards [hp,hq] with y hy hy'
  exact Subtype.ext (tendsto_nhds_unique (hy _ (radial_angular y)) (hy' _ (radial_angular y)))

/-- All hypotheses below concern the external circle, its analytic extension,
the boundary limits and full support. No measurable semiconjugacy or control
of the images of radii is assumed. -/
theorem dense_orbits_from_extension [IsProbabilityMeasure ν]
    [Measure.IsOpenPosMeasure (harmonicMeasure ν p)]
    (hh : Exterior K h) (hk : SiegelCompactum f K) (hp : BoundaryValues h ν p)
    (he : QuasiErgodic g ν)
    (hg : ∀ y : Circle, AnalyticAt ℂ G y) (hH : ∀ y : Circle, AnalyticAt ℂ H y)
    (hG : ∀ y : Circle, G y = g y) (hc : ∀ y : Circle, H y = g.symm y)
    (hinv : ∀ y : Circle, ∀ᶠ z in 𝓝 (y : ℂ), H (G z) = z)
    {r : ℝ} (hr : 1 < r)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) :
    Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      harmonicMeasure ν p (denseOrbits hk.boundary) = 1 := by
  let : Measure.IsOpenPosMeasure (ν.map p) :=
    (inferInstance : Measure.IsOpenPosMeasure (harmonicMeasure ν p))
  have hx := radial_exterior hh hk.compact hk.connected.nonempty hk.branches.source
    hk.invariant hr hext
  refine dense_boundary_of_approach (p := p) f hk.compact.isClosed hk.branches.source hk.invariant
    he h G radial Angular (fun i => (continuous_radial_image hh i).aemeasurable) hp
    (Eventually.of_forall radial_angular) ?_ ?_
  · exact Eventually.of_forall fun y => radial_image_angular (hg y) (hH (g y))
      (hG y) (hinv y) (fun z => by rw [hc,Circle.norm_coe]) ((hx y).mono fun _ a => a.1)
  · exact Eventually.of_forall fun y => (hx y).mono fun _ a => a.2

end ANNS.ChapterIII.Dynamics.Perez