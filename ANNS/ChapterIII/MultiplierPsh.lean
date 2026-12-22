module

public import ANNS.ChapterIII.MultiplierSheaf
public import ANNS.ChapterIII.AtlasEnvelope

/-! # ANNS III.2.133. Plurisubharmonic weights satisfy the measure hypothesis -/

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
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

def extended : WithBot ℝ → EReal
  | ⊥ => ⊥
  | (a : ℝ) => a

theorem extended_mono : Monotone extended := by
  intro a b h
  cases a using WithBot.recBotCoe <;> cases b using WithBot.recBotCoe <;>
    simp_all [extended]

omit [TopologicalSpace X] [BorelSpace X] in
theorem admissible_of_measurable (μ : Measure X) (h : Measurable φ) : Admissible μ φ :=
  (EReal.exp_monotone.measurable.comp h.neg).aemeasurable

variable {u : X → WithBot ℝ} {A : Atlas X}

omit [MeasurableSpace X] [BorelSpace X] in
theorem psh_upper (hu : A.PshOn u univ) : UpperSemicontinuous u :=
  upperSemicontinuousOn_univ_iff.mp hu.upper

theorem psh_admissible (μ : Measure X) (hu : A.PshOn u univ) :
    Admissible μ (extended ∘ u) := by
  have he : ∀ a : WithBot ℝ, ∀ b : ℝ, extended a < (b : EReal) ↔ a < b := by
    intro a b
    cases a using WithBot.recBotCoe <;> simp [extended]
  have h : UpperSemicontinuous (extended ∘ u) := by
    intro x t ht
    cases t using EReal.rec with
    | bot => exact (not_lt_bot ht).elim
    | top =>
      exact Eventually.of_forall fun y ↦ by
        change extended (u y) < ⊤
        cases u y using WithBot.recBotCoe <;> simp [extended]
    | coe t =>
      exact ((psh_upper hu) x _ ((he _ t).mp ht)).mono fun _ hy ↦ (he _ t).mpr hy
  exact admissible_of_measurable μ h.measurable

def pshIdeal (μ : Measure X) (hu : A.PshOn u univ) : DefiningIdeal A.object :=
  ideal A (psh_admissible μ hu)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
