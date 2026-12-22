module

public import ANNS.ChapterIII.PerezRadialLimits
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # ANNS III.3.28–29. Boundary values in the angle coordinate -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology Real

namespace ANNS.ChapterIII.Dynamics.Perez

/-- Literal angle-coordinate form, with Lebesgue measure on [0, 2π).
The same boundary point works for the ordinary ray and for every
non-tangential exterior approach. -/
theorem lemma_3_28_angles {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    (hh : ExteriorHolomorphic K h) (hk : IsCompact K) (hn : K.Nonempty) :
    ∀ᵐ θ ∂volume.restrict (Ico 0 (2*π)), ∃ a ∈ frontier K,
      AlongRadius h (Circle.exp θ) a ∧ ∀ s, Angular (Circle.exp θ) s →
        Tendsto (fun i => h (s i)) atTop (𝓝 a) := by
  obtain ⟨R,hR,hi⟩ := Rays.density_integrable hh hk
  have hw := Rays.integrable_rays hR hi
  rw [restrict_Ioo_eq_restrict_Ioc] at hw
  have he := (ae_restrict_iff' measurableSet_Ioc).mp hw
  have ht := (measurePreserving_sub_right volume (2*π : ℝ)).quasiMeasurePreserving.ae he
  filter_upwards [ae_restrict_of_ae he,ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Ico]
    with θ h₁ h₂ hθ
  have hπ := Real.pi_pos
  have hv : IntegrableOn (Rays.weighted h R (Circle.exp θ)) (Ioo 1 R) := by
    rcases le_or_gt θ π with ha|ha
    · exact h₁ ⟨by linarith [hθ.1],ha⟩
    · rw [← Circle.exp_sub_two_pi θ]
      exact h₂ ⟨by linarith,by linarith [hθ.2]⟩
  obtain ⟨a,ha⟩ := Rays.along_radius hh hR hv
  exact ⟨a,ha.frontier hh.toExterior hn,ha,fun _ hs => ha.angular hh hk hs⟩

/-- Existence, probability and uniqueness of the pushforward in Definition III.3.29.
The full support property is a separate question. -/
theorem harmonic_measure_exists {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ}
    {ν : Measure Circle} [IsProbabilityMeasure ν] (hp : Rays.ProjectsLength ν)
    (hh : ExteriorHolomorphic K h) (hk : IsCompact K) (hn : K.Nonempty) :
    ∃ p : Circle → frontier K, BoundaryValues h ν p ∧
      IsProbabilityMeasure (harmonicMeasure ν p) ∧
      (∀ B : Set (frontier K), MeasurableSet B → harmonicMeasure ν p B = ν (p ⁻¹' B)) ∧
      ∀ q : Circle → frontier K, BoundaryValues h ν q →
        harmonicMeasure ν p = harmonicMeasure ν q := by
  obtain ⟨p,hp'⟩ := lemma_3_28 hp hh hk hn
  exact ⟨p,hp',harmonic_probability hh.toExterior hp',fun _ => harmonic_apply hh.toExterior hp',
    fun _ => harmonic_unique hp'⟩

end ANNS.ChapterIII.Dynamics.Perez
