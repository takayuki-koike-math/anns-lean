import ANNS.ChapterIII.NadelCoherence

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open TopologicalSpace ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry Multiplier WeightedIntegral MeasureTheory Filter Set Hardy
open scoped Topology

open HodgeVolume

section
variable {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

example (J : Ideal R) (z : R) (h : ∀ d : ℕ, ∃ f ∈ J,
    z - f ∈ IsLocalRing.maximalIdeal R ^ (d+1)) : z ∈ J :=
  of_all_jets J z h
end

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [SecondCountableTopology X] [SigmaCompactSpace X]
    {A : Atlas X} {n : ℕ} {b : A.Pure (n+1)}
    {u : X → WithBot ℝ} (g G : Fundamental.Metric b)

example {ρ : X → ℝ} (hc : g.Complete) (hg : g.Kahler)
    (he : Fundamental.Metric.PshExhaustion A ρ)
    (hu : A.PshOn u univ) (hd : BallData g G (extended ∘ u)) :
    (pshIdeal (dV G) hu).IsCoherent :=
  (theorem_2_134_chart g G hc hg he hu hd).2

example (hu : A.PshOn u univ) (hj : Jets A (dV G) (extended ∘ u)) :
    pshIdeal (dV G) hu = generated A (dV G) (extended ∘ u) :=
  eq_generated (psh_admissible _ hu) hj
