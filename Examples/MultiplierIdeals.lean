import ANNS.ChapterIII.MultiplierIdeals

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section
open TopologicalSpace ANNS.ChapterIII ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry Multiplier WeightedIntegral MeasureTheory Filter Set Hardy
open scoped Topology

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ : X → EReal} {x : X} {U : Opens X} {A : Atlas X}

example (hφ : Admissible μ φ) (s : A.Ring U) (hx : x ∈ U) :
    A.object.space.presheaf.germ U x hx s ∈ (ideal A hφ).atPoint x ↔
      Near μ φ (Atlas.extend s) x := at_germ hφ s hx

example [μ.IsOpenPosMeasure] (hφ : Admissible μ φ) (he : ∀ᶠ y in 𝓝 x, φ y = ⊥) :
    (ideal A hφ).atPoint x = ⊥ := polar_stalk A hφ he

example [IsLocallyFiniteMeasure μ] (hφ : Admissible μ φ) {C : ℝ}
    (hp : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, φ y = a ∧ |a| ≤ C) :
    (ideal A hφ).atPoint x = ⊤ := bounded_stalk A hφ hp
end

variable {ι : Type} [Fintype ι] [Nonempty ι] {A : Atlas (W ι)} {ψ : W ι → EReal}
    (hA : ∀ f : W ι → ℂ, A.Good f 0 ↔ AnalyticAt ℂ f 0)
    (hψ : Admissible volume ψ)

include hA in
example (hb : BoundedOff ψ (ballLog (Fintype.card ι + 1)) (fun v ↦ v ≠ 0)) :
    (ideal A hψ).atPoint (0 : W ι) =
    IsLocalRing.maximalIdeal (LocalRing A.object (0 : W ι)) ^ 2 :=
  formula_190_ii hA hψ hb
