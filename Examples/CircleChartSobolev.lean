import ANNS

/-! Consumer checks for the circle theorem in the original chart-defined spaces. -/
noncomputable section
open ANNS ANNS.CircleStandard ANNS.CircleSobolev Set Function MeasureTheory
open scoped ContDiff Manifold
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (C : SmoothBundle.CoordinateCover (E := Fin 1 → ℝ) (r := 1) (LineBundle (2*Real.pi)))
    (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ (C.chart j).source))

example (k : ℕ) : C.SobolevSpace P k ≃L[ℂ] Space k := sobolevFourierEquiv C P k

example (k : ℕ) (f : smoothCircle) :
    sobolevFourierEquiv C P k (C.sobolevInclusion P k (smoothFamily C f))=smoothFourierLM k f :=
  sobolevFourierEquiv_inclusion C P k f

example {k l : ℕ} (hkl : k < l) : IsCompactOperator (C.sobolevLower P hkl.le) :=
  sobolevLower_compact C P hkl

example (k : ℕ) (f : CircleL2) :
    f ∈ range (sobolevCircleL2 C P k) ↔ Summable (fun n ↦ weight k n*‖fourierCoeff f n‖^2) :=
  sobolevCircleL2_mem_range_iff C P k f

example {k : ℕ} (hk : 0 < k) : Injective (sobolevContinuousRepresentative C P hk) :=
  sobolevContinuousRepresentative_injective C P hk

example {k l : ℕ} (hlk : l < k) (u : C.SobolevSpace P k) :
    ContMDiff 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,ℂ) l
      (sobolevContinuousRepresentative C P (lt_of_le_of_lt (Nat.zero_le l) hlk) u) :=
  sobolevRepresentative_contMDiff C P hlk u

example {k l : ℕ} (hlk : l < k) :
    ∃ c : ℝ,0 < c ∧ ∀ u : C.SobolevSpace P k,
      (∑ m : Fin (l+1),‖sobolevContinuousDerivative C P (Nat.le_of_lt_succ m.isLt |>.trans_lt hlk) u‖) ≤ c*‖u‖ :=
  sobolevCl_bound C P hlk

example : Orthonormal ℂ chartFourierBasis := chartFourierBasis_orthonormal

example (n : ℤ) (x : AddCircle (2*Real.pi)) :
    (normalizedMonomial n).val x=(unitCircleHomeomorph x : ℂ)^n/(Real.sqrt (2*Real.pi) : ℂ) :=
  normalizedMonomial_apply n x

example (u : ChartCircleL2) :
    HasSum (fun n ↦ annsCoefficient 0 (chartFourierEquiv 0 u) n • chartFourierBasis n) u :=
  chartFourierBasis_hasSum u

example (t : ℝ) : ‖deriv angleCurve t‖=1 := angleCurve_deriv_norm t
