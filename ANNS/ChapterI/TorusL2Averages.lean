module

public import ANNS.ChapterI.L2Averages
public import ANNS.ChapterI.ConcentrationKernels
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Constructions.Pi

/-! # Appendix I.8.38(i): actual L² torus averaging

The torus is the finite product of period-one quotient circles, equipped with
its actual product Haar probability measure. Euclidean probability kernels
with shrinking supports give L² convergence after quotient pushforward.
The local periodic representative and the derivative-convolution bridge are
separate from this actual L² norm convergence statement.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
open Set Function Filter Topology MeasureTheory

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

abbrev Torus (n : ℕ) := Fin n → AddCircle (1 : ℝ)

abbrev haar (n : ℕ) : Measure (Torus n) := Measure.pi (fun _ : Fin n ↦ AddCircle.haarAddCircle (T := (1 : ℝ)))

abbrev Space (n : ℕ) := Lp ℂ 2 (haar n)

def quotientMap (n : ℕ) (x : Fin n → ℝ) : Torus n := fun i ↦ (x i : AddCircle (1 : ℝ))

theorem quotientMap_continuous (n : ℕ) : Continuous (quotientMap n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (continuous_apply i)

theorem quotientMap_zero (n : ℕ) : quotientMap n 0=0 := rfl

def smoothAverage (n : ℕ) (κ : Measure (Fin n → ℝ)) [IsProbabilityMeasure κ] : Space n →L[ℂ] Space n :=
  L2Translations.averageCLM (haar n) (κ.map (quotientMap n))

theorem smoothAverage_norm_le (n : ℕ) (κ : Measure (Fin n → ℝ)) [IsProbabilityMeasure κ] (u : Space n) :
    ‖smoothAverage n κ u‖ ≤ ‖u‖ := L2Translations.average_norm_le (haar n) _ u

theorem smoothAverage_tendsto (n : ℕ) {ι : Type*} (κ : ι → Measure (Fin n → ℝ))
    [∀ i,IsProbabilityMeasure (κ i)] (l : Filter ι) (r : ι → ℝ)
    (hr : Tendsto r l (𝓝 0)) (hs : ∀ i,∀ᵐ x ∂κ i,‖x‖ ≤ r i) (u : Space n) :
    Tendsto (fun i ↦ smoothAverage n (κ i) u) l (𝓝 u) := by
  have hc := ConcentratingAverages.concentratesAt_of_shrinking_balls κ l 0 r hr (by
    intro i
    simpa only [dist_zero_right] using hs i)
  have hq := hc.map (quotientMap n) (quotientMap_continuous n)
  rw [quotientMap_zero] at hq
  exact L2Translations.average_tendsto (haar n) (fun i ↦ (κ i).map (quotientMap n)) l hq u

end ANNS.TorusL2
