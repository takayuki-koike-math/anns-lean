module

public import ANNS.ChapterIII.NadelApproximation
public import ANNS.ChapterIII.MultiplierSheaf

/-! # ANNS III.2.134. Global holomorphic functions with finite weighted integral -/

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

variable {A : Atlas X}

/-- The space H on the chosen open manifold, regarded as a family of sections. -/
def bergman (A : Atlas X) (μ : Measure X) (φ : X → EReal) : Set (A.Ring ⊤) :=
  {s | (∫⁻ y, density (Atlas.extend s) φ y ∂μ) < ⊤}

def generated (A : Atlas X) (μ : Measure X) (φ : X → EReal) :
    DefiningIdeal A.object :=
  DefiningIdeal.familyHull (R := A.object) (fun i : bergman A μ φ ↦ i.val)

theorem global_mem (hφ : Admissible μ φ) (i : bergman A μ φ) :
    i.val ∈ (ideal A hφ).onOpen ⊤ := by
  intro y _
  refine ⟨⊤,trivial,?_⟩
  exact lt_of_le_of_lt (lintegral_mono_set (subset_univ _)) (by
    rw [Measure.restrict_univ]
    exact i.property)

theorem generated_le (A : Atlas X) (hφ : Admissible μ φ) (x : X) :
    (generated A μ φ).atPoint x ≤ (ideal A hφ).atPoint x :=
  DefiningIdeal.familyHull_le _ _ (global_mem hφ) x

variable [T2Space X] [SecondCountableTopology X]

omit [BorelSpace X] in
theorem generated_coherent (A : Atlas X) (μ : Measure X) (φ : X → EReal) :
    (generated A μ φ).IsCoherent :=
  DefiningIdeal.familyHull_coherent _ (example_2_31_i A.manifold)

def Jets (A : Atlas X) (μ : Measure X) (φ : X → EReal) : Prop :=
  ∀ (U : Opens X) (x : X) (hx : x ∈ U) (f : A.Ring U), Near μ φ (Atlas.extend f) x →
    ∀ d : ℕ, ∃ i : bergman A μ φ,
      A.object.space.presheaf.germ U x hx f - A.object.space.presheaf.germ ⊤ x trivial i.val ∈
        IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (d+1)

theorem eq_generated (hφ : Admissible μ φ) (h : Jets A μ φ) :
    ideal A hφ = generated A μ φ := by
  apply DefiningIdeal.eq_of_jets _ _ A.manifold (global_mem hφ)
  intro x z hz
  obtain ⟨D,hx,f,rfl⟩ := A.object.space.presheaf.exists_germ_eq z
  exact h D x hx f ((at_germ hφ f hx).mp hz)

theorem coherent_of_jets (hφ : Admissible μ φ) (h : Jets A μ φ) :
    (ideal A hφ).IsCoherent := by
  rw [eq_generated hφ h]
  exact generated_coherent A μ φ

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
