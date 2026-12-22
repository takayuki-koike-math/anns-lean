module

public import ANNS.ChapterIII.NadelOpenFinite
public import ANNS.ChapterIII.NadelNearChart
public import ANNS.ChapterIII.MultiplierBounded
public import ANNS.ChapterIII.MultiplierZeroStalk

/-! # ANNS III.2.134. The zero-dimensional and locally polar cases -/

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


variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {φ : X → EReal} {f : X → ℂ} {x : X} {μ : Measure X}

open Atlas ComplexTangent HodgeVolume
variable {A : Atlas X} {B : Atlas Y} {k n : ℕ}

open AnalyticGeometry QuotientCoherence

theorem finite_polar [μ.IsOpenPosMeasure] (A : Atlas X) (hφ : Admissible μ φ)
    (he : ∀ᶠ y in 𝓝 x,φ y = ⊥) : (ideal A hφ).FiniteAt x := by
  obtain ⟨W,hw,ho,hx⟩ := _root_.mem_nhds_iff.mp he
  let U : Opens X := ⟨W,ho⟩
  refine ⟨U,hx,0,fun _ ↦ 0,fun y hy ↦ ?_⟩
  have hz : ∀ᶠ z in 𝓝 (show X from y),φ z = ⊥ := (ho.eventually_mem hy).mono
    (fun _ hz ↦ hw hz)
  rw [polar_stalk A hφ hz,generatedAt,Set.range_eq_empty,Ideal.span_empty]

theorem finite_isolated [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (A : Atlas X) (hφ : Admissible μ φ) (hx : IsOpen ({x} : Set X))
    (he : φ x ≠ ⊤) : (ideal A hφ).FiniteAt x := by
  have ht : ∀ᶠ y in 𝓝 x,y = x := hx.eventually_mem (mem_singleton _)
  by_cases hb : φ x = ⊥
  · exact finite_polar A hφ (ht.mono fun _ hy ↦ hy.symm ▸ hb)
  let U : Opens X := ⟨{x},hx⟩
  have hu : ∀ᶠ y in 𝓝 x, ∃ a : ℝ, φ y = a ∧ |a| ≤ |(φ x).toReal| := by
    filter_upwards [ht] with y hy
    rw [hy]
    exact ⟨_,(EReal.coe_toReal he hb).symm,le_rfl⟩
  refine ⟨U,mem_singleton _,1,fun _ ↦ 1,fun y hy ↦ ?_⟩
  have h : y = x := hy
  subst y
  rw [bounded_stalk A hφ hu,generatedAt,Set.range_const,map_one,Ideal.span_singleton_one]

omit [MeasurableSpace X] [BorelSpace X] in
theorem isolated_of_chart {d : OpenPartialHomeomorph X (H 0)} (hx : x ∈ d.source) :
    IsOpen ({x} : Set X) := by
  have he : ({x} : Set X) = d.source := by
    ext y
    exact ⟨fun hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx,
      fun hy ↦ d.injOn hy hx (Subsingleton.elim _ _)⟩
  rw [he]
  exact d.open_source

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
