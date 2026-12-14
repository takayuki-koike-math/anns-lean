module

public import ANNS.ChapterI.CircleEllipticRegularity
public import ANNS.ChapterI.EllipticClosedRange

/-! # I.8.31 and I.8.33 for scalar circle elliptic operators

The kernel of the actual Sobolev extension consists precisely of smooth
solutions and is finite dimensional. Its ambient orthogonal complement
satisfies the strong estimate, and the Sobolev range is closed. All analytic
premises are discharged by the preceding circle proofs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical InnerProductSpace

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

variable (k m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0)

include ha in
theorem scalarElliptic_kernel_finite : FiniteDimensional ℂ (sobolevOperator k (m+1) a).ker := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_apriori k m a ha
  exact EllipticEstimate.finiteDimensional_kernel _ _
    (lower_compact (Nat.lt_add_of_pos_right (Nat.succ_pos m))) hc.le hb

include ha in
theorem scalarElliptic_kernel_smooth (u : Space (k+(m+1)))
    (hu : sobolevOperator k (m+1) a u=0) :
    ∃ g : smoothCircle,smoothFourierLM (k+(m+1)) g=u ∧ smoothOperator (m+1) a g=0 := by
  exact scalarElliptic_regular k m a ha u 0 (by simpa only [map_zero] using hu)

def scalarKernelMap : (smoothOperator (m+1) a).ker →ₗ[ℂ] (sobolevOperator k (m+1) a).ker where
  toFun g := ⟨smoothFourierLM (k+(m+1)) g.val,by
    change sobolevOperator k (m+1) a (smoothFourierLM (k+(m+1)) g.val)=0
    rw [sobolevOperator_smooth,show smoothOperator (m+1) a g.val=0 from g.property,map_zero]⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (map_smul _ _ _)

include ha in
theorem scalarKernelMap_bijective : Bijective (scalarKernelMap k m a) := by
  constructor
  · intro f g h
    apply Subtype.ext
    exact smoothFourierLM_injective (k+(m+1)) (congrArg Subtype.val h)
  · intro u
    obtain ⟨g,hg,hPg⟩ := scalarElliptic_kernel_smooth k m a ha u.val u.property
    exact ⟨⟨g,hPg⟩,Subtype.ext hg⟩

def scalarKernelEquiv : (smoothOperator (m+1) a).ker ≃ₗ[ℂ] (sobolevOperator k (m+1) a).ker :=
  LinearEquiv.ofBijective (scalarKernelMap k m a) (scalarKernelMap_bijective k m a ha)

include k ha in
theorem scalarElliptic_smoothKernel_finite : FiniteDimensional ℂ (smoothOperator (m+1) a).ker := by
  let : FiniteDimensional ℂ (sobolevOperator k (m+1) a).ker := scalarElliptic_kernel_finite k m a ha
  exact (scalarKernelEquiv k m a ha).symm.finiteDimensional

include ha in
theorem scalarElliptic_complement_estimate :
    ∃ c : ℝ,0 < c ∧ ∀ u : Space (k+(m+1)),
      lower (Nat.le_add_right k (m+1)) u ∈
        (EllipticEstimate.ambientKernel (lower (Nat.le_add_right k (m+1))) (sobolevOperator k (m+1) a))ᗮ →
      ‖u‖ ≤ c*‖sobolevOperator k (m+1) a u‖ := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_apriori k m a ha
  exact EllipticEstimate.complement_coercive _ _ (lower_injective _)
    (lower_compact (Nat.lt_add_of_pos_right (Nat.succ_pos m))) hc.le hb

include ha in
theorem scalarElliptic_range_closed : IsClosed ((sobolevOperator k (m+1) a).range : Set (Space k)) := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_apriori k m a ha
  exact EllipticEstimate.range_closed _ _ (lower_injective _)
    (lower_compact (Nat.lt_add_of_pos_right (Nat.succ_pos m))) hc.le hb

end ANNS.CircleSobolev
