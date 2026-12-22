module

public import ANNSUedaBridge.PerezComparison266
public import ANNSUedaBridge.PerezComparison265
public import ANNS.ChapterIII.PerezRotationLimits

/-! # ANNS III.3.30. Dynamics on the boundary of a constructed compactum -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez

open MeasureTheory
variable {f : OpenPartialHomeomorph ℂ ℂ} {U V : Set ℂ} {θ : ℝ}

/-- The geometric data of the construction in III.3.18. No statement
about angle comparison, boundary values, or orbits is included. -/
def DiscLimit (f : OpenPartialHomeomorph ℂ ℂ) (U : Set ℂ) (θ : ℝ) (V : Set ℂ) : Prop :=
  ∃ (β : ℕ → ℝ) (K : ℕ → NonemptyCompacts ℂ) (L : NonemptyCompacts ℂ),
    Tendsto β atTop (𝓝 θ) ∧ Tendsto K atTop (𝓝 L) ∧ V = fill L ∧
    ∀ i, SiegelCompactum (rotated f θ (β i)) (K i) ∧
      (K i : Set ℂ) ⊆ closure U ∧ ((K i : Set ℂ) ∩ frontier U).Nonempty ∧
      ∃ φ R, ContactDisc (rotated f θ (β i)) (β i) U φ R ∧
        (K i : Set ℂ) = fill (closure (φ '' ball 0 R))

theorem DiscLimit.external_angle (seq : DiscLimit f U θ V) (hu : Admissible f U)
    (hk : SiegelCompactum f V) (hv : V ⊆ closure U) : ExternalAngle f V θ := by
  obtain ⟨β,K,L,hb,ht,rfl,h⟩ := seq
  apply comparison_266 hu hb ht _ (fun i => (h i).1) (fun i => (h i).2.1)
    (fun i => (h i).2.2.1) hk hv
  intro i
  obtain ⟨hi,_,_,φ,R,hd,e⟩ := h i
  rw [e] at hi ⊢
  exact hd.external_angle hi

/-- Dense bilateral orbits for an irrational multiplier, with full
exterior harmonic measure and for every version of the radial limits
in the exterior chart obtained in the proof. -/
theorem dense_orbits_of_disc_limit (seq : DiscLimit f U θ V) (hu : Admissible f U)
    (hk : SiegelCompactum f V) (hv : V ⊆ closure U) (hi : Irrational θ) :
    Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
    ∃ (h : OpenPartialHomeomorph ℂ ℂ) (p : Circle → frontier V),
      ExteriorHolomorphic V h ∧ BoundaryValues h normalizedLength p ∧
      IsProbabilityMeasure (harmonicMeasure normalizedLength p) ∧
      harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 ∧
      ∀ q : Circle → frontier V, BoundaryValues h normalizedLength q →
        harmonicMeasure normalizedLength p = harmonicMeasure normalizedLength q := by
  obtain ⟨h,hh,rot⟩ := (seq.external_angle hu hk hv).rotation_of_266
  obtain ⟨p,hp,hm,_,_,uniq⟩ := harmonic_measure_full hh hk.compact hk.connected.nonempty
  obtain ⟨a,b,c⟩ := dense_orbits_of_266 hh hk hi rot hp
  exact ⟨a,b,h,p,hh,hp,hm,c,uniq⟩

end ANNS.ChapterIII.Dynamics.Perez
