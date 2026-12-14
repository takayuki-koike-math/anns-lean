module

public import ANNS.ChapterI.CircleWeakScalarEquation

/-! # Maximal weak domains and smooth regularity for scalar circle elliptic operators

Every smooth-coefficient elliptic scalar operator has exactly its Sobolev
domain as maximal weak L² domain. The proved Sobolev regularity now applies
to solutions starting only in actual L², without a weak regularity input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem smoothL2_monomial_inner (n : ℤ) (u : CircleL2) :
    inner ℂ (smoothL2 (smoothFourierMonomial n)) u=coefficient 0 (zeroFourierEquiv.symm u) n := by
  obtain ⟨u,rfl⟩ := zeroFourierEquiv.surjective u
  change inner ℂ (zeroFourierEquiv (smoothFourierLM 0 (smoothFourierMonomial n))) (zeroFourierEquiv u)=_
  rw [zeroFourierEquiv.inner_map_map,LinearIsometryEquiv.symm_apply_apply,monomial_inner_zero]

theorem weakScalar_unique (m : ℕ) (a : Fin (m+1) → smoothCircle) {u v w : CircleL2}
    (hv : HasWeakScalarEquation m a u v) (hw : HasWeakScalarEquation m a u w) : v=w := by
  apply zeroFourierEquiv.symm.injective
  apply coefficient_injective 0
  funext n
  have h := (hv (smoothFourierMonomial n)).symm.trans (hw (smoothFourierMonomial n))
  simpa only [smoothL2_monomial_inner] using h

theorem sobolev_weakScalarEquation (m : ℕ) (a : Fin (m+1) → smoothCircle) (u : Space (0+m)) :
    HasWeakScalarEquation m a (toCircleL2 (0+m) u) (zeroFourierEquiv (sobolevOperator 0 m a u)) := by
  intro f
  refine (smoothFourierLM_dense (0+m)).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
  rintro _ ⟨g,rfl⟩
  rw [toCircleL2_smoothL2,sobolevOperator_smooth]
  exact scalarFormalAdjoint_pairing m a f g

theorem weakScalar_iff_sobolev (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) (u v : CircleL2) :
    HasWeakScalarEquation m a u v ↔
      ∃ w : Space (0+m),toCircleL2 (0+m) w=u ∧ zeroFourierEquiv (sobolevOperator 0 m a w)=v := by
  constructor
  · intro h
    obtain ⟨w,hw⟩ := weakScalar_sobolev_domain m a ha u v h
    have hw' : toCircleL2 (0+m) w=u := by
      rw [Nat.zero_add]
      exact hw
    refine ⟨w,hw',?_⟩
    have hg := sobolev_weakScalarEquation m a w
    rw [hw'] at hg
    exact weakScalar_unique m a hg h
  · rintro ⟨w,rfl,rfl⟩
    exact sobolev_weakScalarEquation m a w

theorem weakScalar_iff_graph (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) (u v : CircleL2) :
    HasWeakScalarEquation m a u v ↔ (u,v) ∈ (circleScalarOperator m a).graph := by
  rw [weakScalar_iff_sobolev m a ha,circleScalarOperator_graph]

theorem weakScalar_regular (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) (u : CircleL2) (f : smoothCircle)
    (h : HasWeakScalarEquation (m+1) a u (smoothL2 f)) :
    ∃ g : smoothCircle,smoothL2 g=u ∧ smoothOperator (m+1) a g=f := by
  obtain ⟨w,hw,hd⟩ := (weakScalar_iff_sobolev (m+1) a ha u (smoothL2 f)).mp h
  have H : sobolevOperator 0 (m+1) a w=smoothFourierLM 0 f := zeroFourierEquiv.injective hd
  obtain ⟨g,hg,hgf⟩ := scalarElliptic_regular 0 m a ha w f H
  refine ⟨g,?_,hgf⟩
  rw [← toCircleL2_smoothL2 (0+(m+1)) g,hg,hw]

end ANNS.CircleSobolev
