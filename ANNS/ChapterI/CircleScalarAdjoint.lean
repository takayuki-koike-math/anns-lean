module

public import ANNS.ChapterI.CircleWeakScalarRegularity

/-! # Actual adjoints of arbitrary-order scalar elliptic circle operators

The weak-domain theorem identifies the full von Neumann adjoint with the
proved formal-adjoint coefficient expression. Domains are equal Sobolev
domains. Formal symmetry therefore implies actual self-adjointness.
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

theorem circleScalarOperator_adjoint (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) :
    (circleScalarOperator m a).adjoint=circleScalarOperator m (scalarFormalAdjointCoefficients m a) := by
  apply LinearPMap.eq_of_eq_graph
  ext p
  rw [circleScalarOperator_adjoint_graph,circleScalarOperator_graph,
    ← weakScalar_iff_sobolev _ _ (scalarFormalAdjointCoefficients_elliptic m a ha)]
  simp only [HasWeakScalarEquation,scalarFormalAdjointTest_double]

theorem circleScalarOperator_adjoint_domain (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0) :
    (circleScalarOperator m a).adjoint.domain=(circleScalarOperator m a).domain := by
  rw [circleScalarOperator_adjoint m a ha]
  ext u
  simp only [circleScalarOperator_domain]

theorem circleScalarOperator_eq_of_smooth (m : ℕ) (a b : Fin (m+1) → smoothCircle)
    (h : ∀ f : smoothCircle,smoothOperator m a f=smoothOperator m b f) :
    circleScalarOperator m a=circleScalarOperator m b := by
  have he : sobolevOperator 0 m a=sobolevOperator 0 m b := by
    apply ContinuousLinearMap.ext
    intro u
    refine (smoothFourierLM_dense (0+m)).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) u
    rintro _ ⟨f,rfl⟩
    rw [sobolevOperator_smooth,sobolevOperator_smooth,h f]
  unfold circleScalarOperator
  rw [he]

theorem circleScalarOperator_selfAdjoint (m : ℕ) (a : Fin (m+1) → smoothCircle)
    (ha : ∀ x,(a (Fin.last m)).val x ≠ 0)
    (hformal : ∀ f : smoothCircle,scalarFormalAdjointTest m a f=smoothOperator m a f) :
    (circleScalarOperator m a).adjoint=circleScalarOperator m a := by
  rw [circleScalarOperator_adjoint m a ha]
  apply circleScalarOperator_eq_of_smooth
  intro f
  exact (scalarFormalAdjointTest_formula m a f).symm.trans (hformal f)

theorem circleScalarOperator_adjoint_regular (m : ℕ) (a : Fin (m+2) → smoothCircle)
    (ha : ∀ x,(a (Fin.last (m+1))).val x ≠ 0) (u : CircleL2) (f : smoothCircle)
    (h : (u,smoothL2 f) ∈ (circleScalarOperator (m+1) a).adjoint.graph) :
    ∃ g : smoothCircle,smoothL2 g=u ∧ scalarFormalAdjointTest (m+1) a g=f := by
  rw [circleScalarOperator_adjoint (m+1) a ha] at h
  have hb := scalarFormalAdjointCoefficients_elliptic (m+1) a ha
  obtain ⟨g,hg,hBg⟩ := weakScalar_regular m (scalarFormalAdjointCoefficients (m+1) a) hb u f
    ((weakScalar_iff_graph (m+1) _ hb u (smoothL2 f)).mpr h)
  exact ⟨g,hg,(scalarFormalAdjointTest_formula (m+1) a g).trans hBg⟩

end ANNS.CircleSobolev
