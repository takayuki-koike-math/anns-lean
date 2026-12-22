module

public import ANNS.ChapterIII.ConvolutionLowerBound

/-! # ANNS III.2.112. Decreasing convolution on a smaller ball and increasing convergence of the metric -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Representation

open Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open MeasureTheory Metric Function ComplexTangent Bidegree TopologicalSpace CompactlySupportedContinuousMap
open scoped Topology ENNReal ContDiff CompactlySupported ComplexOrder ComplexConjugate

open Positivity OneOne Levi Hypersurface Jet MeasureCoefficients TensorProduct Complex
open scoped TensorProduct

variable {n : ℕ} {Ω : Opens (H n)} {f : H n → ℝ} {x v : H n}

open Mollifier
open scoped Convolution
variable {s t r : ℝ} {g : H n → ℝ} {u : H n → WithBot ℝ} {V U : Set (H n)}

/-- The functions F j are weights. The last clause concerns finite a.e.
representatives and the infimum clause includes poles. -/
structure Regularizes (V : Set (H n)) (f : H n → ℝ) (u : H n → WithBot ℝ)
    (B : H n → ℝ) (F : ℕ → H n → ℝ) : Prop where
  smooth : ∀ j,ContDiff ℝ ∞ (F j)
  psh : ∀ j,Psh V (Plane.ofReal (F j))
  bound : ∀ j,∀ y ∈ V,∀ v,B v ≤ traceDir v (F j) y
  decreases : ∀ y ∈ V,Antitone (fun j ↦ F j y)
  infimum : EqOn (fun y ↦ ⨅ j,(F j y : WithBot ℝ)) u V
  increases : ∀ y ∈ V,Monotone (fun j ↦ Real.exp (-F j y))
  metric_limit : ∀ᵐ y ∂volume.restrict V,
    Tendsto (fun j ↦ Real.exp (-F j y)) atTop (𝓝 (Real.exp (-f y)))

variable {B : H n → ℝ}

theorem regularizes_on (hu : RepOn Ω f u) (hb : DominatesTrace Ω f B)
    (hg : LocallyIntegrable g volume) (ho : IsOpen V) (hr : 0 < r)
    (hp : ∀ s : ℝ,0 < s → s ≤ r → Psh U (Plane.ofReal (smooth s g)))
    (hV : Room V r U) (hs : U ⊆ Ω) (he : EqOn g f U) :
    Regularizes V f u B (fun j ↦ smooth (radius r j) g) := by
  have hi := hV.subset hr.le
  have hm (x) (hx : x ∈ V) (s t : ℝ) (h₀ : 0 < s) (h₁ : s ≤ t) (h₂ : t ≤ r) :=
    weak_radius hg hp hr h₀ h₁ (hV.mono h₂ x hx)
  have hd (x) (hx : x ∈ V) : Antitone (fun j ↦ smooth (radius r j) g x) :=
    fun _ _ h ↦ hm x hx _ _ (radius_pos hr _) (radius_anti hr.le h) (radius_le hr.le _)
  have hv (s : ℝ) (h₀ : 0 < s) (h₁ : s ≤ r) := (hp s h₀ h₁).mono hi
  refine ⟨fun j ↦ smooth_contDiff (radius_pos hr _) hg,
    fun j ↦ hv _ (radius_pos hr _) (radius_le hr.le _),?_,hd,?_,?_,?_⟩
  · intro j y hy
    have hz := hV.mono (radius_le hr.le j) y hy
    exact hb.smooth hg (radius_pos hr j) (hz.trans hs) (he.mono hz)
  · exact (decreasing_rep hg ho hr hv hm (he.mono hi)).unique (hu.mono (hi.trans hs)) ho
  · intro y hy i j hij
    exact Real.exp_le_exp.mpr (neg_le_neg (hd y hy hij))
  filter_upwards [ae_restrict_of_ae (tendsto_ae hg),ae_restrict_mem ho.measurableSet] with y hy hv
  rw [← he (hi hv)]
  exact Real.continuous_exp.continuousAt.tendsto.comp (hy.comp (radius_tendsto hr)).neg

end ANNS.ChapterIII.Plurisubharmonic.Representation
