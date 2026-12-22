module

public import ANNS.ChapterIII.NadelMass
public import ANNS.ChapterIII.StrictCutoff

/-! # ANNS III.2.134. A compactly supported smooth cutoff preserving the finite weighted mass -/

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

open scoped ContDiff
variable {A : Atlas X} {χ : X → ℝ}

def cut (χ : X → ℝ) (f : X → ℂ) (y : X) := (χ y : ℂ) * f y

theorem cut_finite (hc : Continuous χ) (hk : HasCompactSupport χ)
    (ht : tsupport χ ⊆ U) (hi : (∫⁻ y in (U : Set X), density f φ y ∂μ) < ⊤) :
    FiniteMass μ φ (cut χ f) := by
  have hb : IsCompact (Set.range (fun y ↦ ‖(χ y : ℂ)‖ ^ 2)) := by
    have he : HasCompactSupport (fun y ↦ ‖(χ y : ℂ)‖ ^ 2) :=
      hk.comp_left (g := fun r : ℝ ↦ ‖(r : ℂ)‖ ^ 2) (by simp)
    exact he.isCompact_range ((Complex.continuous_ofReal.comp hc).norm.pow 2)
  obtain ⟨C,hC⟩ := hb.bddAbove
  apply finite_domination (C := C) (G := (U : Set X).indicator (density f φ)) _
  · refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ U
    · rw [indicator_of_mem hy,density,density,cut,norm_mul,mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _),mul_assoc]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hC (mem_range_self y))) _
    have h0 : χ y = 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h ↦ hy (ht h)) |>.eq_of_nhds
    simp [density,cut,h0]
  · rwa [lintegral_indicator U.isOpen.measurableSet]

omit [MeasurableSpace X] [BorelSpace X] in
theorem cut_continuous (hc : A.RealCOn ∞ χ univ)
    (ht : tsupport χ ⊆ U) (s : A.Ring U) : Continuous (cut χ (Atlas.extend s)) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases hy : y ∈ U
  · exact (hc y trivial).continuousAt.ofReal.mul (Atlas.extend_good s hy).continuousAt
  apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show y ∉ tsupport χ from
    fun h ↦ hy (ht h))] with z hz
  simp [cut,show χ z = 0 from hz]

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoff [T2Space X] (A : Atlas X) (hx : x ∈ U) :
    ∃ χ : X → ℝ, A.RealCOn ∞ χ univ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨χ,hs,hk,ht,he⟩ := Atlas.smooth_cutoff (A.admits_chart x) (A.mem x)
    U.isOpen hx (q := fun _ ↦ 1) contDiff_const
  refine ⟨χ,hs,hk,ht,?_⟩
  filter_upwards [((A.chart x).e.continuousAt (A.mem x)).eventually he,
    (A.chart x).e.eventually_left_inverse (A.mem x)] with y hy he'
  simpa only [Function.comp_apply,he'] using hy

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
