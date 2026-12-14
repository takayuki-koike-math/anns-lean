import ANNS

/-! Actual variable-coefficient circle elliptic operators: estimates and regularity. -/
noncomputable section
open ANNS CircleSobolev
open scoped ContDiff
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

example : ∃ c : ℝ,0 < c ∧ ∀ u : Space (k+(m+1)),
    ‖u‖ ≤ c*(‖sobolevOperator k (m+1) a u‖+‖lower (Nat.le_add_right k (m+1)) u‖) :=
  scalarElliptic_apriori k m a ha

example (u : Space (k+(m+1))) (f : smoothCircle)
    (hf : sobolevOperator k (m+1) a u=smoothFourierLM k f) :
    ∃ g : smoothCircle,smoothFourierLM (k+(m+1)) g=u ∧ smoothOperator (m+1) a g=f :=
  scalarElliptic_regular k m a ha u f hf

example : FiniteDimensional ℂ (smoothOperator (m+1) a).ker :=
  scalarElliptic_smoothKernel_finite k m a ha

example : IsClosed ((sobolevOperator k (m+1) a).range : Set (Space k)) :=
  scalarElliptic_range_closed k m a ha

example (P : SquareSmoothPartition (E := Fin 1 → ℝ)
    (fun j ↦ ((CircleStandard.bundleCover (2*Real.pi)).chart j).source)) :
    ((CircleStandard.bundleCover (2*Real.pi)).differentialRealization P
      (CircleStandard.scalarBundleOperator (m+1) a) k).IsClosed :=
  CircleStandard.scalarRealization_closed P k m a ha

example (f : smoothCircle) : (∃ g : smoothCircle,smoothDerivative 1 g=f) ↔ averageLM f=0 :=
  exists_primitive_iff_average_zero f

example : Module.finrank ℂ PeriodicFirstCohomology=1 := periodicFirstCohomology_finrank
