module

public import ANNS.ChapterIII.NadelScalarChart
public import ANNS.ChapterIII.NadelScalarMass

/-! # ANNS III.2.134. The scalar cutoff estimate from the singular estimate (187) -/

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

theorem read_sub (a : P.Inside ⊤) (v w : ∀ y,Fibre g h a.val.dim 0 y) :
    readCanonical g h a (fun y ↦ v y - w y) =
      readCanonical g h a v - readCanonical g h a w := by
  funext y
  by_cases hy : a.val.e y ∈ a.val.domain <;>
    simp [readCanonical, fieldCoeff, hy]

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    (G : Fundamental.Metric b)

theorem corrects_of_113 {s : P.SingularMetric} {ρ ε : X → ℝ}
    (hc : g.Complete) (hg : g.Kahler) (he : Fundamental.Metric.PshExhaustion A ρ)
    (hε : Continuous ε) (hp : ∀ y,0 < ε y) (hl : SingularLower g s ε)
    (reg : RegularizationInput g s ε) (hb : BoundedChart c)
    {C : ℝ} (hC : ∀ y,detIn G (centeredDisplay c hs e) y ≤ C)
    {φ : X → EReal} {d : ℕ}
    (hφ : ∀ᵐ y ∂dV G, jetWeight c φ d y = (s.weight (centeredDisplay c hs e).val y : EReal))
    (v : Tests P (n+1) 0) (hm : Integrable
      (fieldMass g h s (testField g h (testD P (n+1) 0 v))) (dV g)) :
    ∃ f : X → ℂ, Corrects c G φ d
      (readCanonical g h (centeredDisplay c hs e) (testField g h v)) f := by
  let a := centeredDisplay c hs e
  obtain ⟨f,hf,ht⟩ := solve_cutoff g h hc hg he hε hp hl reg v hm
  obtain ⟨F,hF,hF'⟩ := ht a (canonicalSlot (n+1))
  have hw := canonical_weak c g h hs e hF hF'
  rw [read_sub] at hw
  exact ⟨readCanonical g h a f, corrects_of_weighted c G hs hb hw
    (readCanonical_finite g h a s G (fun _ ↦ trivial) hC hφ hf.2.2.1)⟩

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
