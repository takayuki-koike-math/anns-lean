module

public import ANNSUeda.Suspension.TubularModel
public import ANNSUeda.UedaFrame

/-! # ANNS IV.7. IV.7.2 for a unitary multiplier and any fixed unitary comparison. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200

open ANNS ANNS.ChapterIII.EllipticVariation
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
namespace Data
variable (S : Data) {z u w : ℂ} {p q r : ℂ × ℂ}

open SmoothCurve

theorem thin : interior S.center = ∅ := SmoothCurve.empty S.smooth S.compact

/-- P_f in the original charts when the multiplier has norm one. -/
def pf (hu : ‖S.μ‖ = 1) : Line S.cover.domain := (S.system hu).ueda S.thin

theorem pf_equation (hu : ‖S.μ‖ = 1) (i j : ℂ) (x : S.Surface)
    (hx : x ∈ (S.chart i).source ∩ (S.chart j).source) :
    S.wcoord i x = (S.pf hu).g i j x *
      (S.factor (S.chart i x) (S.chart j x) * S.wcoord j x) :=
  (S.system hu).ueda_eq S.thin i j x hx

theorem unitary_4_7_2 (hu : ‖S.μ‖ = 1) :
    (S.germ.Linearizable ↔ S.Tubular) ∧
    (S.Tubular ↔ (S.pf hu).TrivialNear S.center) := by
  refine ⟨(S.unitary_tubular_iff hu).symm,?_⟩
  exact (S.unitary_tubular_iff hu).trans
    ((System.ueda_trivial_iff S.smooth S.compact (S.order hu) S.thin).trans
      (S.unitary_linearization_iff hu)).symm

theorem unitary_comparison_iff (hu : ‖S.μ‖ = 1)
    {J : Type} {V : Set S.Surface} {A : System S.center J V} (ha : A.Order 1) :
    S.germ.Linearizable ↔ (A.ueda S.thin).TrivialNear S.center :=
  ((S.unitary_4_7_2 hu).1.trans (S.unitary_4_7_2 hu).2).trans
    (System.ueda_invariant S.smooth S.compact (S.order hu) ha S.thin)

end Data

end
end ANNS.ChapterIV.Suspension
