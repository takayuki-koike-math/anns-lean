module

public import ANNS.ChapterI.TorusL2Averages
public import ANNS.ChapterI.ProbabilityKernels

/-! # Appendix I.8.38(i): normalized Euclidean kernels converge in torus L²

The smoothing formula is the actual Banach-valued integral of translated
L² classes against θ(y)dy. Nonnegativity, integral one, and shrinking support
give norm convergence. No pointwise convergence argument substitutes for L².
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.TorusL2
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem smoothAverage_integral (n : ℕ) (κ : Measure (Fin n → ℝ)) [IsProbabilityMeasure κ] (u : Space n) :
    smoothAverage n κ u=∫ y,L2Translations.shift (haar n) (quotientMap n y) u ∂κ := by
  change (∫ t,L2Translations.shift (haar n) t u ∂κ.map (quotientMap n))=_
  exact integral_map (quotientMap_continuous n).aemeasurable
    (L2Translations.shift_continuous (haar n) u).aestronglyMeasurable

def mollify (n : ℕ) (θ : (Fin n → ℝ) → ℝ) (u : Space n) : Space n :=
  ∫ y,θ y • L2Translations.shift (haar n) (quotientMap n y) u

theorem mollify_eq_average (n : ℕ) (θ : (Fin n → ℝ) → ℝ) (hc : Continuous θ)
    (hs : HasCompactSupport θ) (hn : ∀ y,0 ≤ θ y) (hm : ∫ y,θ y=1) (u : Space n) :
    mollify n θ u= L2Translations.average (haar n)
      ((ProbabilityKernels.measure volume θ).map (quotientMap n)) u := by
  let : IsProbabilityMeasure (ProbabilityKernels.measure volume θ) :=
    ProbabilityKernels.probability volume θ (hc.integrable_of_hasCompactSupport hs) hn hm
  rw [← L2Translations.averageCLM_apply]
  change mollify n θ u=smoothAverage n (ProbabilityKernels.measure volume θ) u
  rw [smoothAverage_integral,ProbabilityKernels.integral_eq volume θ hc.measurable hn]
  rfl

theorem mollify_tendsto (n : ℕ) {ι : Type*} (θ : ι → (Fin n → ℝ) → ℝ)
    (hc : ∀ i,Continuous (θ i)) (hk : ∀ i,HasCompactSupport (θ i))
    (hn : ∀ i y,0 ≤ θ i y) (hm : ∀ i,∫ y,θ i y=1)
    (l : Filter ι) (r : ι → ℝ) (hr : Tendsto r l (𝓝 0))
    (hs : ∀ i y,θ i y ≠ 0 → ‖y‖ ≤ r i) (u : Space n) :
    Tendsto (fun i ↦ mollify n (θ i) u) l (𝓝 u) := by
  let κ := fun i ↦ ProbabilityKernels.measure (volume : Measure (Fin n → ℝ)) (θ i)
  let : ∀ i,IsProbabilityMeasure (κ i) := fun i ↦
    ProbabilityKernels.probability volume (θ i) ((hc i).integrable_of_hasCompactSupport (hk i)) (hn i) (hm i)
  have h := smoothAverage_tendsto n κ l r hr (fun i ↦
    (ProbabilityKernels.ae_support volume (θ i) (hc i).measurable).mono (fun y hy ↦ hs i y hy)) u
  have he (i : ι) : mollify n (θ i) u=smoothAverage n (κ i) u :=
    mollify_eq_average n (θ i) (hc i) (hk i) (hn i) (hm i) u
  simp_rw [he]
  exact h

end ANNS.TorusL2
