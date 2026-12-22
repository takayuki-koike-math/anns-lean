module

public import ANNSUedaBridge.PerezAngleTransport
public import ANNSUedaBridge.PerezConstructedCompactum

/-! # ANNS III.3.30. Two-sided dense orbits and exterior harmonic measure -/

@[expose] public section
noncomputable section
open Set Function Filter Metric MeasureTheory
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez

variable {K U : Set ℂ} {θ : ℝ} {f h : OpenPartialHomeomorph ℂ ℂ}
    {p : Circle → frontier K}

/-- Theorem III.3.30 (Pérez-Marco). The geometric hypothesis on K is
the construction in III.3.18. The angle comparison is proved from that
construction. The conclusion holds for every choice of the radial values
of III.3.29 and every holomorphic exterior chart. -/
theorem theorem_3_30 (seq : DiscLimit f U θ K) (hu : Admissible f U)
    (hk : SiegelCompactum f K) (hv : K ⊆ closure U) (hi : Irrational θ)
    (hh : ExteriorHolomorphic K h) (hp : BoundaryValues h normalizedLength p) :
    Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 :=
  dense_orbits_of_266 hh hk hi ((seq.external_angle hu hk hv).in_chart hk hh) hp

/-- Start with the germ and its admissible domain. The construction
supplies K, an exterior chart and the harmonic measure simultaneously. -/
theorem dense_compactum (hu : Admissible f U) (hd : deriv f 0 = multiplier θ)
    (hi : Irrational θ) :
    ∃ (K : Set ℂ) (hk : SiegelCompactum f K), K ⊆ closure U ∧
      (K ∩ frontier U).Nonempty ∧ DiscLimit f U θ K ∧
      Dense (denseOrbits hk.boundary) ∧ IsGδ (denseOrbits hk.boundary) ∧
      ∃ (h : OpenPartialHomeomorph ℂ ℂ) (p : Circle → frontier K),
        ExteriorHolomorphic K h ∧ BoundaryValues h normalizedLength p ∧
        IsProbabilityMeasure (harmonicMeasure normalizedLength p) ∧
        harmonicMeasure normalizedLength p (denseOrbits hk.boundary) = 1 := by
  obtain ⟨K,hk,hv,hb,seq⟩ := compactum_with_disc_limit hu hd
  obtain ⟨d,g,h,p,hh,hp,hm,hf,_⟩ := dense_orbits_of_disc_limit seq hu hk hv hi
  exact ⟨K,hk,hv,hb,seq,d,g,h,p,hh,hp,hm,hf⟩

end ANNS.ChapterIII.Dynamics.Perez
