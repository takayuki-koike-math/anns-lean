module

public import ANNS.ChapterI.PairedExteriorLeibniz
public import ANNS.ChapterI.ConnectionLocality

/-! # Dual-connection cancellation in the full exterior Leibniz rule

The negative-transpose dual is the constructed dual connection. The equality
is an equality of forms, in every pair of degrees, rather than a coefficient
directional derivative identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1400000
open Function Equiv

namespace ANNS.ExteriorPairing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [FiniteDimensional ℂ F] {p q : ℕ}

theorem wedge_rawAction_cancellation (A : ConnectionForms.OneForm E F)
    (a : Form E F (Fin p)) (b : Form E (F →L[ℂ] ℂ) (Fin q)) :
    (((wedgeFinRealCLM (F := F)).flip b).comp (ConnectionForms.rawAction E F p a A))+
      ((wedgeFinRealCLM a).comp (ConnectionForms.rawAction E (F →L[ℂ] ℂ) q b
        (ConnectionForms.dualOneForm E F A)))=0 := by
  ext u v
  change wedge (ConnectionForms.coefficientAction E F p (A u) a) b (v ∘ finSumFinEquiv)+
    wedge a (ConnectionForms.coefficientAction E (F →L[ℂ] ℂ) q
      (ConnectionForms.dualMatrix F (A u)) b) (v ∘ finSumFinEquiv)=0
  simp only [wedge_apply,← coefficient_eq_wedge]
  exact coefficient_connection_cancellation _ _ a b

theorem wedge_action_cancellation (A : ConnectionForms.OneForm E F)
    (a : Form E F (Fin p)) (b : Form E (F →L[ℂ] ℂ) (Fin q)) :
    reindex (ExteriorProduct.leftSumEquiv p q) (wedge (ConnectionForms.action E F p a A) b)+
      ((-1 : ℤ)^p) • reindex (ExteriorProduct.rightSumEquiv p q)
        (wedge a (ConnectionForms.action E (F →L[ℂ] ℂ) q b (ConnectionForms.dualOneForm E F A)))=0 := by
  have H := congrArg (ExteriorDerivative.alternation E ℂ (p+q))
    (wedge_rawAction_cancellation A a b)
  rw [map_add,map_zero] at H
  change ContinuousAlternatingMap.alternatizeUncurryFin
      (((wedgeFinRealCLM (F := F)).flip b).comp (ConnectionForms.rawAction E F p a A))+
    ContinuousAlternatingMap.alternatizeUncurryFin
      ((wedgeFinRealCLM a).comp (ConnectionForms.rawAction E (F →L[ℂ] ℂ) q b
        (ConnectionForms.dualOneForm E F A)))=0 at H
  rw [alternation_wedge_left,alternation_wedge_right] at H
  exact H

theorem covariantExterior_wedge (A : E → ConnectionForms.OneForm E F)
    (α : E → Form E F (Fin p)) (β : E → Form E (F →L[ℂ] ℂ) (Fin q)) {x : E}
    (hα : DifferentiableAt ℝ α x) (hβ : DifferentiableAt ℝ β x) :
    extDeriv (fun y ↦ wedgeFinRealCLM (α y) (β y)) x=
      reindex (ExteriorProduct.leftSumEquiv p q) (wedge (ConnectionForms.covariantExterior E F p A α x) (β x))+
        ((-1 : ℤ)^p) • reindex (ExteriorProduct.rightSumEquiv p q)
          (wedge (α x) (ConnectionForms.covariantExterior E (F →L[ℂ] ℂ) q
            (fun y ↦ ConnectionForms.dualOneForm E F (A y)) β x)) := by
  rw [extDeriv_wedge α β hα hβ]
  ext v
  have H : coefficient (v ∘ ExteriorProduct.leftSumEquiv p q)
      (ConnectionForms.action E F p (α x) (A x)) (β x)+
      ((-1 : ℤ)^p) • coefficient (v ∘ ExteriorProduct.rightSumEquiv p q) (α x)
        (ConnectionForms.action E (F →L[ℂ] ℂ) q (β x) (ConnectionForms.dualOneForm E F (A x)))=0 := by
    simpa only [ContinuousAlternatingMap.add_apply,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.coe_zero,Pi.zero_apply,
      reindex_apply,wedge_apply,← coefficient_eq_wedge] using
        congrArg (fun a ↦ a v) (wedge_action_cancellation (A x) (α x) (β x))
  simp only [ConnectionForms.covariantExterior,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,
    reindex_apply,wedge_apply,← coefficient_eq_wedge,map_add,add_apply,smul_add]
  linear_combination -H

end ANNS.ExteriorPairing
