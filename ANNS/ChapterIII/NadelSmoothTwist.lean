module

public import ANNS.ChapterIII.NadelIntrinsicCoherence
public import ANNS.ChapterIII.MultiplierRepresentatives
public import ANNS.ChapterIII.AtlasPotential

/-! # ANNS III.2.134. Local smooth twists and changes of a representative on a null set -/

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


open Atlas ComplexTangent HodgeVolume ChartModel
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {a c : Chart X}
    (ha : A.Admits a) {x : X} {φ ψ : X → EReal} {f : X → ℂ}

open scoped ContDiff
variable {U : Opens X} {v : X → ℝ}

theorem localMass_shift (hv : ContinuousAt v x) (he : ∀ᶠ y in 𝓝 x,ψ y = φ y + v y) :
    LocalMass A ψ f x ↔ LocalMass A φ f x := by
  have hx := A.mem x
  have ht := (A.chart x).e.tendsto_symm hx
  have hc : ContinuousAt (v ∘ (A.chart x).e.symm) ((A.chart x).e x) := by
    rw [ContinuousAt,Function.comp_apply,(A.chart x).e.left_inv hx]
    exact hv.tendsto.comp ht
  apply shift_continuous hc
  exact ht.eventually he

include ha in
theorem localMass_ae (hx : x ∈ a.e.source) (hu : x ∈ U)
    (he : φ ∘ a.e.symm =ᵐ[volume.restrict (Atlas.Potential.region a U : Set _)] ψ ∘ a.e.symm) :
    LocalMass A φ f x ↔ LocalMass A ψ f x := by
  rw [localMass_iff ha hx,localMass_iff ha hx]
  exact Multiplier.ae_iff (U := Atlas.Potential.region a U) (mem_coords hx hu) he

def LocallyPshPlusSmooth (A : Atlas X) (φ : X → EReal) : Prop :=
  ∀ x,∃ (U : Opens X) (u : X → WithBot ℝ) (v : X → ℝ), x ∈ U ∧ A.PshOn u U ∧
    A.RealCOn ∞ v U ∧ ∀ y ∈ U, φ y = extended (u y) + v y

theorem LocallyPshPlusSmooth.models (h : LocallyPshPlusSmooth A φ) : LocallyEquivalentToPsh A φ := by
  intro x
  obtain ⟨U,u,v,hx,hu,hv,he⟩ := h x
  refine ⟨U,u,hx,hu,fun y hy f ↦ ?_⟩
  exact (localMass_shift (hv y hy).continuousAt
    ((U.isOpen.eventually_mem hy).mono fun z hz ↦ he z hz)).symm

theorem coherent_of_psh_plus_smooth (h : LocallyPshPlusSmooth A φ) :
    (intrinsic h.models).IsCoherent := intrinsic_coherent _

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
