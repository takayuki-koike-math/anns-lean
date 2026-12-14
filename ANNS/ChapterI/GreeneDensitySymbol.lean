module

public import ANNS.ChapterI.GreeneDivergence

/-! # The density-weighted principal symbol and the scalar system of I.8.40
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

def divergenceForm (P : Divergence n) (F : Chart n → ℂ) (y : Chart n) : ℂ :=
  -∑ i,∑ j,diff [i] (fun z ↦ (P.coeff i j z : ℂ) * diff [j] F z) y

def quadratic (P : Divergence n) (y ξ : Chart n) : ℝ :=
  P.ρ y * ∑ i,∑ j,P.a y i j * ξ i * ξ j

theorem Good.quadratic_pos (h : P.Good U) (hx : x ∈ U) (ξ : Chart n) (hξ : ξ ≠ 0) :
    0 < P.quadratic x ξ := by
  apply mul_pos (h.positive _ hx)
  have hp := (h.definite x hx).dotProduct_mulVec_pos hξ
  simpa [dotProduct,Matrix.mulVec,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc] using hp

theorem Good.form_eq (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hx : x ∈ U) :
    P.divergenceForm (fun y ↦ (f y : ℂ)) x = ((P.ρ x * P.delta f x : ℝ) : ℂ) := by
  have he : P.cDelta (fun y ↦ (f y : ℂ)) x = (P.delta f x : ℂ) := h.cDelta ho hf hx
  rw [Complex.ofReal_mul,← he]
  unfold Divergence.cDelta divergenceForm
  rw [← mul_assoc,← Complex.ofReal_mul,mul_neg,mul_inv_cancel₀ (h.positive x hx).ne']
  simp

theorem Good.expression (h : P.Good U) (ho : IsOpen U) :
    Expression U 2 P.divergenceForm (fun y ξ ↦ -(P.quadratic y ξ : ℂ)) := by
  have hd (i j : Fin n) := (Expression.atom ho [j] (show [j].length ≤ 1 by simp)
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.coeff i j))).derivative ho i
  have he := Expression.sum Finset.univ (fun i ↦ Expression.sum Finset.univ (hd i))
  refine (he.mul (contDiffOn_const (c := (-1:ℂ)))).congr (fun f _ y _ ↦ ?_) ?_
  · simp [divergenceForm]
  · intro y _ ξ
    simp [quadratic,topWord,realCovector,Divergence.coeff,Finset.mul_sum,
      mul_comm,mul_left_comm]

/-- A concrete scalar system with the weighted differential expression.
The sign and factor of the Riemannian density are included in its symbol. -/
structure Model (P : Divergence n) (U : Set (Chart n)) where
  A : Coefficients n 1 2
  smooth : SmoothCoefficients U A
  action : ∀ F,ContDiff ℝ ∞ F → EqOn (systemEntry A 0 0 F) (P.divergenceForm F) U
  principal : ∀ x ∈ U,∀ ξ,symbolMatrix A x (realCovector ξ) 0 0 = -(P.quadratic x ξ : ℂ)

theorem Good.model_exists (h : P.Good U) (ho : IsOpen U) : Nonempty (Model P U) := by
  obtain ⟨c,hc,he,hs⟩ := h.expression ho
  refine ⟨⟨fun z y ↦ Matrix.of fun _ _ ↦ c z y,fun z _ _ ↦ hc z,
    fun f hf y hy ↦ (he f hf y hy).symm,?_⟩⟩
  intro y hy ξ
  rw [top_entries]
  exact (hs y hy ξ).symm

variable (B : Model P U)

theorem Model.negative (h : P.Good U) (hx : x ∈ U) : ScalarPrincipal.NegativeScalar B.A x := by
  intro ξ hξ
  refine ⟨_,h.quadratic_pos hx ξ hξ,fun v ↦ ?_⟩
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [CoordinatePDE.symbol,Matrix.toLin'_apply,Matrix.mulVec,dotProduct,
    B.principal x hx,Complex.real_smul]

theorem Model.elliptic (h : P.Good U) (hx : x ∈ U) : EllipticAt B.A x := by
  intro ξ hξ u v he
  obtain ⟨c,hc,hs⟩ := B.negative h hx ξ hξ
  rw [hs,hs] at he
  exact smul_right_injective _ (neg_ne_zero.mpr hc.ne') he

end Divergence

end ANNS.GreeneWu
