module

public import ANNS.ChapterI.CircleRegularityInstance

/-! Consumers of the actual weak-L², adjoint-domain and smooth-range results. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Bundle MeasureTheory
open scoped lp ContDiff Manifold Classical

namespace ANNS.Examples.CircleWeakElliptic
open CircleSobolev CircleStandard
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

example (m : ℕ) (u : CircleL2) (f : smoothCircle)
    (h : HasWeakCircleDerivative m u
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ f.val)) :
    ∃ g : smoothCircle,
      ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ g.val=u ∧
      smoothDerivative m g=f := weakCircleDerivative_regular m u f h

example (m : ℕ) : (circleDerivative m).adjoint.domain=(circleDerivative m).domain :=
  circleDerivative_adjoint_domain m

example (m : ℕ) : (circleDerivative (2*m)).adjoint=circleDerivative (2*m) :=
  circleDerivative_even_selfAdjoint m

example {m : ℕ} (hm : 0 < m) : (circleDerivative m).toFun.range=circleAverage.ker :=
  circleDerivative_range hm

example {m : ℕ} (hm : 0 < m) : IsCompactOperator (circleGreen m) := circleGreen_compact hm

example (m : ℕ) (u : CircleL2) :
    (circleGreen m u,u-circleConstantProjection u) ∈ (circleDerivative m).graph :=
  circleGreen_graph m u

example {m : ℕ} (hm : 0 < m) (u : CircleL2) :
    u ∈ (circleDerivative m).ker ↔ circleConstantProjection u=u := circleDerivative_kernel_iff hm u

local notation "C₀" => bundleCover (2*Real.pi)
variable (P : SquareSmoothPartition (E := Fin 1 → ℝ) (fun j ↦ ((C₀).chart j).source))

example (m : ℕ) : (C₀).SobolevSmoothRegularity P (derivativeBundleOperator m) :=
  derivativeBundle_regular P m

example {m : ℕ} (hm : 0 < m) :
    IsClosed ((derivativeBundleOperator m).map.range : Set (C₀).compatible) :=
  derivativeBundleOperator_range_closed hm

example (m : ℕ) (u v : CircleL2) : HasWeakCircleDerivative m u v ↔
    ∃ w : (C₀).SobolevSpace P (0+m),sobolevCircleL2 C₀ P (0+m) w=u ∧
      zeroFourierEquiv (sobolevFourierEquiv C₀ P 0
        ((C₀).differentialSobolev P (derivativeBundleOperator m) 0 w))=v :=
  weakCircleDerivative_iff_chart P m u v

end ANNS.Examples.CircleWeakElliptic
