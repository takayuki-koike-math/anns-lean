module

public import ANNS.ChapterIII.MultiplierShift
public import ANNS.ChapterIII.MultiplierPsh

/-! # ANNS III.2.133. Changing a representative on a null set -/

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

omit [BorelSpace X] in
theorem Near.of_ae (h : Near μ φ f x) (hu : x ∈ U) (he : φ =ᵐ[μ.restrict (U : Set X)] ψ) :
    Near μ ψ f x := by
  obtain ⟨V,hv,hv'⟩ := h
  let S : Set X := (U ⊓ V : Opens X)
  have hh : φ =ᵐ[μ.restrict S] ψ :=
    he.filter_mono (ae_mono (Measure.restrict_mono (show S ⊆ U from inter_subset_left) le_rfl))
  refine ⟨U ⊓ V,⟨hu,hv⟩,?_⟩
  have hd : density f ψ =ᵐ[μ.restrict S] density f φ := by
    filter_upwards [hh] with y hy
    rw [density,density,hy]
  rw [lintegral_congr_ae hd]
  exact lt_of_le_of_lt (lintegral_mono_set (show S ⊆ V from inter_subset_right)) hv'

omit [BorelSpace X] in
theorem ae_iff (hu : x ∈ U) (he : φ =ᵐ[μ.restrict (U : Set X)] ψ) :
    Near μ φ f x ↔ Near μ ψ f x :=
  ⟨fun h ↦ h.of_ae hu he,fun h ↦ h.of_ae hu he.symm⟩

theorem perturbation (A : Atlas X) (hφ : Admissible μ φ) (hψ : Admissible μ ψ)
    (h : ∀ x, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∃ a : ℝ, ψ y = φ y + a ∧ |a| ≤ C) :
    ideal A hψ = ideal A hφ := by
  apply DefiningIdeal.ext_open
  intro D
  apply Ideal.ext
  intro s
  exact forall_congr' fun y ↦ forall_congr' fun _ ↦ shift (h y).choose_spec

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
