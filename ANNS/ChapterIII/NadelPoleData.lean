module

public import ANNS.ChapterIII.NadelAnnularData
public import ANNS.ChapterIII.NadelPoleShift

/-! # ANNS III.2.134. Solving all scalar cutoff problems in a centered chart -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (G : Fundamental.Metric b)

/-- Curvature, regularizability, and identification of the local representative.
The input contains no solution of a differential equation. -/
def PoleData (φ : X → EReal) (d : ℕ) : Prop :=
  ∃ (s : P.SingularMetric) (ε : X → ℝ), Continuous ε ∧ (∀ y,0 < ε y) ∧
    SingularLower g s ε ∧ RegularizationInput g s ε ∧
      ∀ᵐ y ∂dV G, jetWeight c φ d y = (s.weight (centeredDisplay c hs e).val y : EReal)

variable [T2Space X]

include h in
theorem cutoff_of_pole_data {ρ : X → ℝ}
    (hc : g.Complete) (hg : g.Kahler) (he : Fundamental.Metric.PshExhaustion A ρ)
    (hb : BoundedChart c) {C : ℝ} (hC : ∀ y,detIn G (centeredDisplay c hs e) y ≤ C)
    {φ : X → EReal} (hp : ∀ d, PoleData c g hs e G φ d) :
    CutoffSolvability c G φ := by
  intro U s χ hχ hk ht h1 W hw hi d
  let a := centeredDisplay c hs e
  obtain ⟨σ,ε,hε,he',hl,hr,hσ⟩ := hp d
  obtain ⟨K,u,v,hK,hsub,hx,hv,ho,hD⟩ := annular_data g h (a := a)
    (fun _ ↦ trivial) s hχ hk ht h1
  have hφ : ∀ᵐ y ∂dV G, φ y + jetShift c d y = (σ.weight a.val y : EReal) := by
    filter_upwards [hσ] with y hy
    exact (jetWeight_eq c φ d y).symm.trans hy
  have hm := derivative_integrable g h G (a := a) (fun _ ↦ trivial)
    (jetShift_continuous c hs d hx) hφ hK (hsub.trans hw)
    (testD P a.val.dim 0 u) (testD P a.val.dim 0 v) ho hD hi
  rw [← hv]
  exact corrects_of_113 c g h hs e G hc hg he hε he' hl hr hb hC hσ v hm

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
