module

public import ANNS.ChapterIII.NadelPoleData
public import ANNS.ChapterIII.TrivialPresentation

/-! # ANNS III.2.134. The local Bergman construction with center-dependent logarithmic poles -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge CauchyRiemann
open Bundle
variable {V : X → Type} [∀ y,AddCommGroup (V y)] [∀ y,Module ℂ (V y)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {b : A.Pure (n+1)} (g : Fundamental.Metric b) (h : P.Metric)
    (hs : ∀ y,y ∈ c.e.source) (e : P.Frame ⊤)

open HolBundle.ProductBundle
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
   [SecondCountableTopology X] (G : Fundamental.Metric b) {u : X → WithBot ℝ}

abbrev unitFrame (A : Atlas X) : (bundle A 1).Frame ⊤ := (bundle A 1).localFrame ()

def BallData (φ : X → EReal) : Prop :=
  ∀ x : X, ∃ (c : Center A x n) (hs : ∀ y,y ∈ c.e.source),
    BoundedChart c ∧ (∃ C : ℝ,∀ y,detIn G (centeredDisplay c hs (unitFrame A)) y ≤ C) ∧
      ∀ d, PoleData c g hs (unitFrame A) G φ d

omit [SecondCountableTopology X] in
theorem corrections_of_poles {ρ : X → ℝ} {φ : X → EReal}
    (hc : g.Complete) (hg : g.Kahler) (he : Fundamental.Metric.PshExhaustion A ρ)
    (hd : BallData g G φ) :
    ∀ x : X, ∃ c : Center A x n,
      (∀ y,y ∈ c.e.source) ∧ CutoffSolvability c G φ := by
  intro x
  obtain ⟨c,hs,hb,⟨C,hC⟩,hp⟩ := hd x
  obtain ⟨s,_⟩ := hp 0
  exact ⟨c,hs,cutoff_of_pole_data c g s.reference hs (unitFrame A) G hc hg he hb hC hp⟩

theorem theorem_2_134_chart {ρ : X → ℝ}
    (hc : g.Complete) (hg : g.Kahler) (he : Fundamental.Metric.PshExhaustion A ρ)
    (hu : A.PshOn u univ) (hd : BallData g G (extended ∘ u)) :
    pshIdeal (dV G) hu = generated A (dV G) (extended ∘ u) ∧
      (pshIdeal (dV G) hu).IsCoherent := by
  have hj := corrections_of_poles g G hc hg he hd
  exact ⟨pshIdeal_eq_generated G hu hj,coherent_of_corrections G hu hj⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
