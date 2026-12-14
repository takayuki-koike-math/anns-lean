module

public import ANNS.ChapterI.CircleIntrinsicSobolevOperator
public import ANNS.ChapterI.CircleEllipticKernel
public import ANNS.ChapterI.SobolevOperatorRealization
public import ANNS.ChapterI.EllipticNormTransport

/-! # Circle elliptic theory in the chart-defined bundle Sobolev spaces

I.8.29–31 are proved here for every scalar positive-order differential
operator on the circle with nowhere-zero leading coefficient. The estimate,
closed realization and finite kernel concern the actual chart completion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1800000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩
local notation "C₀" => bundleCover (2*Real.pi)

variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((C₀).chart j).source))
    (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

include ha in
theorem scalarSobolev_apriori : ∃ c : ℝ,0 < c ∧
    EllipticEstimate.Estimate ((C₀).sobolevLower P (k := k) (l := k+(m+1)) (Nat.le_add_right k (m+1)))
      ((C₀).differentialSobolev P (scalarBundleOperator (m+1) a) k) c := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_apriori k m a ha
  exact EllipticEstimate.transport (sobolevFourierEquiv C₀ P (k+(m+1)))
    (sobolevFourierEquiv C₀ P k) _ _ _ _
    (sobolevFourierEquiv_lower C₀ P (Nat.le_add_right k (m+1)))
    (scalarSobolev_fourier P k (m+1) a) hc hb

include ha in
theorem scalarRealization_closed :
    ((C₀).differentialRealization P (scalarBundleOperator (m+1) a) k).IsClosed := by
  obtain ⟨c,hc,hb⟩ := scalarSobolev_apriori P k m a ha
  exact EllipticEstimate.realization_closed _ _ ((C₀).sobolevLower_injective P _) hc.le hb

include ha in
theorem scalarSobolev_kernel_finite :
    FiniteDimensional ℂ ((C₀).differentialSobolev P (scalarBundleOperator (m+1) a) k).ker := by
  obtain ⟨c,hc,hb⟩ := scalarSobolev_apriori P k m a ha
  exact EllipticEstimate.finiteDimensional_kernel _ _
    (sobolevLower_compact C₀ P (Nat.lt_add_of_pos_right (Nat.succ_pos m))) hc.le hb

end ANNS.CircleStandard
