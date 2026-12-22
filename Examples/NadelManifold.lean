import ANNS.ChapterIII.NadelManifold

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open TopologicalSpace ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry Multiplier MeasureTheory Filter Set HodgeVolume
open ComplexTangent Bundle HolBundle HolBundle.Presentation

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {u : X → WithBot ℝ} (hu : A.PshOn u univ)

example : (intrinsic (LocallyEquivalentToPsh.psh hu)).IsCoherent :=
  theorem_2_134 hu

example {U : Opens X} {x : X} (hx : x ∈ U) (f : A.Ring U) :
    A.object.space.presheaf.germ U x hx f ∈
      (intrinsic (LocallyEquivalentToPsh.psh hu)).atPoint x ↔
        LocalMass A (extended ∘ u) (Atlas.extend f) x :=
  intrinsic_at_germ _ hx f

variable {V : X → Type} [∀ x,AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {s : P.SingularMetric}

example (h : PshWeights s) : (ofWeights h).IsCoherent := theorem_2_134_metric h

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {n : ℕ} {b : A.Pure n} (g : Fundamental.Metric b)

example : (pshIdeal (dV g) hu).IsCoherent := theorem_2_134_psh g hu

example (hs : s.Semipositive) : (s.multiplier g).IsCoherent := coherent_of_semipositive g hs
