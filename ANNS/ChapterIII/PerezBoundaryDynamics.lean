module

public import ANNS.ChapterIII.PerezRotationDynamics
public import ANNS.ChapterIII.PerezAngleLimits

/-! # ANNS III.3.29–30. Harmonic measure and two-sided orbits -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h f : OpenPartialHomeomorph ℂ ℂ} {θ : ℝ}

/-- Definition III.3.29 with the normalized circle measure of III.3.4. -/
theorem harmonic_measure_normalized (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ p : Circle → frontier K, BoundaryValues h normalizedLength p ∧
      IsProbabilityMeasure (harmonicMeasure normalizedLength p) ∧
      (∀ B : Set (frontier K), MeasurableSet B →
        harmonicMeasure normalizedLength p B = normalizedLength (p ⁻¹' B)) ∧
      ∀ q : Circle → frontier K, BoundaryValues h normalizedLength q →
        harmonicMeasure normalizedLength p = harmonicMeasure normalizedLength q := by
  let _ := normalizedLength_probability
  exact harmonic_measure_exists (ν := normalizedLength)
    (normalizedLength_projection (-(1:ℝ)/2)) hh hk hn

/-- III.3.30 for a given compactum, assuming the rotation comparison (266)
and full support. The extensions and boundary values are constructed. -/
theorem dense_orbits_of_comparison (hh : ExteriorHolomorphic K h)
    (hk : SiegelCompactum f K) (hi : Irrational θ)
    (rot : ∀ (g : Circle ≃ₜ Circle) (G : ℂ → ℂ) (r : ℝ) (hg : PreservesUnitOrientation g),
      1 < r → Collar.Extends g G →
      (∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) →
      unitRotationNumber hg = (θ : AddCircle (1:ℝ)))
    (support : ∀ q : Circle → frontier K, BoundaryValues h normalizedLength q →
      Measure.IsOpenPosMeasure (harmonicMeasure normalizedLength q)) :
    ∃ p : Circle → frontier K, BoundaryValues h normalizedLength p ∧
      IsProbabilityMeasure (harmonicMeasure normalizedLength p) ∧
      Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 := by
  obtain ⟨p,hp,hprob,_⟩ := harmonic_measure_normalized hh hk.compact hk.connected.nonempty
  obtain ⟨g,G,H,r,hg,hr,_,hG,hH,hext,_⟩ := lemma_3_20 hh hk.compact hk.connected.nonempty
    hk.branches.source hk.invariant hk.branches.regular hk.branches.inverse
  let _ := support p hp
  exact ⟨p,hp,hprob,dense_orbits_of_external_rotation hh.toExterior hk hG hH hr hext
    hi (rot g G r hg hr hG hext) hp⟩

end ANNS.ChapterIII.Dynamics.Perez
