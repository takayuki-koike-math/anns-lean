module

public import ANNS.ChapterIII.NadelChartMeasure
public import ANNS.ChapterIII.NadelCutoff

/-! # ANNS III.2.134. The holomorphic approximant obtained by solving the cutoff equation -/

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

open CauchyRiemann
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    {b : A.Pure k} (g : Fundamental.Metric b) {φ : X → EReal}
    {U : Opens X} {χ : X → ℝ} {d : ℕ}

/-- The scalar weak equation and the two weighted estimates on the correction. -/
def Corrects (φ : X → EReal) (d : ℕ) (w v : X → ℂ) : Prop :=
  WeakSolution (imageOpen c) ((w - v) ∘ parameter c) ∧
  FiniteMass (dV g) φ v ∧ Near volume (poleWeight c φ d) (v ∘ parameter c) 0

theorem approximate (hs : ∀ y, y ∈ c.e.source) (hφ : Admissible (dV g) φ)
    {C : ℝ} (hb : ∀ᶠ y in 𝓝 x, φ y ≤ C)
    (hx : x ∈ U) (s : A.Ring U) {w v : X → ℂ}
    (hw : Continuous w) (hw' : w =ᶠ[𝓝 x] Atlas.extend s)
    (hi : FiniteMass (dV g) φ w) (hv : Corrects c g φ d w v) :
    ∃ i : bergman A (dV g) φ,
      A.object.space.presheaf.germ U x hx s - A.object.space.presheaf.germ ⊤ x trivial i.val ∈
        IsLocalRing.maximalIdeal (LocalRing A.object x) ^ (d+1) := by
  obtain ⟨F,hF⟩ := weak_section c hs (w - v) hv.1
  have he : Atlas.extend F =ᵐ[dV g] w - v := chart_ae c g hs (Q := fun y ↦
    Atlas.extend F y = (w-v) y) hF
  have hm : F ∈ bergman A (dV g) φ :=
    (hi.sub hv.2.1 hφ hw.aemeasurable).congr he.symm
  refine ⟨⟨F,hm⟩,jets_of_integral c hb hx trivial s F ?_⟩
  have hp : Near volume (poleWeight c φ d)
      ((w ∘ parameter c) - (Atlas.extend F ∘ parameter c)) 0 := by
    apply hv.2.2.congr_ae (origin_mem c)
    filter_upwards [hF] with z hz
    rw [Pi.sub_apply,hz,Function.comp_apply,Function.comp_apply,Function.comp_apply,Pi.sub_apply,
      sub_sub_cancel]
  exact hp.congr ((hw'.comp_tendsto (parameter_tendsto c)).sub EventuallyEq.rfl)

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
