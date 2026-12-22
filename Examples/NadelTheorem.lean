import ANNS.ChapterIII.NadelTheorem

set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open TopologicalSpace ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry Multiplier MeasureTheory Filter Set HodgeVolume
open ComplexTangent Bundle HolBundle HolBundle.Presentation

open Hodge

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [SigmaCompactSpace X] [T2Space X] {A : Atlas X} {n : ℕ} {b : A.Pure n}
    (g : Fundamental.Metric b) (L : HolBundle.Object A 1) {s : L.data.SingularMetric}
    {ρ ε : X → ℝ} (hg : g.Kahler) (hρ : Fundamental.Metric.PshExhaustion A ρ)
    (hc : Continuous ε) (hp : ∀ x,0 < ε x)

include hg hρ hc hp

example (hs : SingularLower g s ε) (reg : RegularizationInput g s ε) :
    Cartan.PositiveVanishing
      ((Modules.tensor (s.multiplier g).asModule).obj (Tangent.omegaWith b n L)) :=
  theorem_2_135 g L hg hρ hc hp hs reg

example (hs : SingularLower g s ε) (k : L.data.Metric)
    (he : s.Equivalent (SingularMetric.ofSmooth k)) :
    Cartan.PositiveVanishing
      ((Modules.tensor (s.multiplier g).asModule).obj (Tangent.omegaWith b n L)) :=
  theorem_2_135_smooth g L hg hρ hc hp hs k he

example {a : ℕ → L.data.Metric} (ha : IncreasesTo g a s)
    (hk : ∀ j,SmoothCurvatureLower g (a j) ε) {q : ℕ} (hq : 0 < q) :
    CategoryTheory.Limits.IsZero ((sheafCohomology (TopCat.of X) _ ⊤ q).obj
      ((Modules.tensor (s.multiplier g).asModule).obj (Tangent.omegaWith b n L))) :=
  theorem_2_135_monotone g L hg hρ hc hp ha hk q hq
