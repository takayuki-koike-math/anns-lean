module

public import ANNS.ChapterIII.NadelSolvedJet

/-! # ANNS III.2.134. From solutions of the cutoff equations to the coherent Bergman ideal -/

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
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal}

/-- Solvability at a fixed point for cutoff sections of finite weighted norm. -/
def CutoffSolvability (φ : X → EReal) : Prop :=
  ∀ (U : Opens X) (s : A.Ring U) (χ : X → ℝ), A.RealCOn ∞ χ univ →
    HasCompactSupport χ → tsupport χ ⊆ U → (∀ᶠ y in 𝓝 x, χ y = 1) →
    (W : Opens X) → tsupport χ ⊆ W →
    (∫⁻ y in (W : Set X), density (Atlas.extend s) φ y ∂dV g) < ⊤ →
    ∀ d : ℕ, ∃ v : X → ℂ, Corrects c g φ d (cut χ (Atlas.extend s)) v

variable [T2Space X] [SecondCountableTopology X] {u : X → WithBot ℝ}

omit [SecondCountableTopology X] in
theorem jets_of_corrections (hu : A.PshOn u univ)
    (hc : ∀ x : X, ∃ c : Center A x n,
      (∀ y, y ∈ c.e.source) ∧ CutoffSolvability c g (extended ∘ u)) :
    Jets A (dV g) (extended ∘ u) := by
  intro U x hx s h d
  obtain ⟨c,hs,solve⟩ := hc x
  obtain ⟨V,hxV,hV⟩ := h
  obtain ⟨χ,hχ,hk,ht,he⟩ := cutoff A (show x ∈ U ⊓ V from ⟨hx,hxV⟩)
  have htU : tsupport χ ⊆ U := fun _ hy ↦ (ht hy).1
  have htV : tsupport χ ⊆ V := fun _ hy ↦ (ht hy).2
  have hi := cut_finite (continuous_iff_continuousAt.mpr fun y ↦
    (hχ y trivial).continuousAt) hk htV hV
  obtain ⟨v,hv⟩ := solve U s χ hχ hk htU he V htV hV d
  obtain ⟨C,hC⟩ := upper_near (psh_upper hu) x
  refine approximate c g hs (psh_admissible _ hu) hC hx s
    (cut_continuous hχ htU s) ?_ hi hv
  filter_upwards [he] with y hy
  simp [cut,hy]

theorem pshIdeal_eq_generated (hu : A.PshOn u univ)
    (hc : ∀ x : X, ∃ c : Center A x n,
      (∀ y, y ∈ c.e.source) ∧ CutoffSolvability c g (extended ∘ u)) :
    pshIdeal (dV g) hu = generated A (dV g) (extended ∘ u) :=
  eq_generated (psh_admissible _ hu) (jets_of_corrections g hu hc)

theorem coherent_of_corrections (hu : A.PshOn u univ)
    (hc : ∀ x : X, ∃ c : Center A x n,
      (∀ y, y ∈ c.e.source) ∧ CutoffSolvability c g (extended ∘ u)) :
    (pshIdeal (dV g) hu).IsCoherent :=
  coherent_of_jets (psh_admissible _ hu) (jets_of_corrections g hu hc)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
