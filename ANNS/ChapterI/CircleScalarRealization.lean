module

public import ANNS.ChapterI.CircleMultiplierAdjoint
public import ANNS.ChapterI.CircleEllipticKernel

/-! # Actual circle L² realizations of scalar differential operators

The domain is the actual Sobolev inclusion. The adjoint graph is characterized
by smooth-test pairings, proved using density in the strong graph norm. This
characterization does not assume elliptic regularity or an adjoint-domain formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def circleScalarOperator (m : ℕ) (a : Fin (m+1) → smoothCircle) : Operator.Map CircleL2 CircleL2 :=
  EllipticEstimate.realization (toCircleL2 (0+m))
    (zeroFourierEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp (sobolevOperator 0 m a))

theorem circleScalarOperator_graph (m : ℕ) (a : Fin (m+1) → smoothCircle) (u v : CircleL2) :
    (u,v) ∈ (circleScalarOperator m a).graph ↔
      ∃ w : Space (0+m),toCircleL2 (0+m) w=u ∧ zeroFourierEquiv (sobolevOperator 0 m a w)=v := by
  rw [circleScalarOperator,EllipticEstimate.realization_graph _ _ (toCircleL2_injective (0+m))]
  change (∃ w : Space (0+m),(toCircleL2 (0+m) w,zeroFourierEquiv (sobolevOperator 0 m a w))=(u,v)) ↔ _
  simp only [Prod.mk.injEq]

theorem circleScalarOperator_domain (m : ℕ) (a : Fin (m+1) → smoothCircle) (u : CircleL2) :
    u ∈ (circleScalarOperator m a).domain ↔ u ∈ range (toCircleL2 (0+m)) := by
  rw [LinearPMap.mem_domain_iff]
  simp only [circleScalarOperator_graph]
  constructor
  · rintro ⟨v,w,hw,_⟩; exact ⟨w,hw⟩
  · rintro ⟨w,rfl⟩; exact ⟨_,w,rfl,rfl⟩

theorem circleScalarOperator_dense (m : ℕ) (a : Fin (m+1) → smoothCircle) :
    Dense ((circleScalarOperator m a).domain : Set CircleL2) := by
  have h : ((circleScalarOperator m a).domain : Set CircleL2)=range (toCircleL2 (0+m)) :=
    Set.ext (circleScalarOperator_domain m a)
  rw [h]
  exact toCircleL2_dense (0+m)

theorem toCircleL2_smoothL2 (k : ℕ) (f : smoothCircle) :
    toCircleL2 k (smoothFourierLM k f)=smoothL2 f := by
  rw [toCircleL2_smooth,smoothL2_eq_toLp]

theorem circleScalarOperator_smooth_graph (m : ℕ) (a : Fin (m+1) → smoothCircle) (f : smoothCircle) :
    (smoothL2 f,smoothL2 (smoothOperator m a f)) ∈ (circleScalarOperator m a).graph := by
  rw [circleScalarOperator_graph]
  refine ⟨smoothFourierLM (0+m) f,toCircleL2_smoothL2 (0+m) f,?_⟩
  rw [sobolevOperator_smooth]
  rfl

theorem circleScalarOperator_adjoint_graph (m : ℕ) (a : Fin (m+1) → smoothCircle) (u v : CircleL2) :
    (u,v) ∈ (circleScalarOperator m a).adjoint.graph ↔
      ∀ f : smoothCircle,inner ℂ (smoothL2 (smoothOperator m a f)) u=inner ℂ (smoothL2 f) v := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (circleScalarOperator_dense m a),Submodule.mem_adjoint_iff]
  constructor
  · intro h f
    exact sub_eq_zero.mp (h _ _ (circleScalarOperator_smooth_graph m a f))
  · intro h x y hxy
    obtain ⟨w,rfl,rfl⟩ := (circleScalarOperator_graph m a x y).mp hxy
    apply sub_eq_zero.mpr
    refine (smoothFourierLM_dense (0+m)).induction ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) w
    rintro _ ⟨f,rfl⟩
    rw [sobolevOperator_smooth,toCircleL2_smoothL2]
    exact h f

theorem circleScalarOperator_closed (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) : (circleScalarOperator (m+1) a).IsClosed := by
  obtain ⟨c,hc,hb⟩ := scalarElliptic_apriori 0 m a ha
  apply EllipticEstimate.realization_closed _ _ (toCircleL2_injective (0+(m+1))) hc.le
  intro w
  change ‖w‖ ≤ c*(‖zeroFourierEquiv (sobolevOperator 0 (m+1) a w)‖+
    ‖zeroFourierEquiv (lower (Nat.zero_le (0+(m+1))) w)‖)
  rw [zeroFourierEquiv.norm_map,zeroFourierEquiv.norm_map]
  exact hb w

end ANNS.CircleSobolev
