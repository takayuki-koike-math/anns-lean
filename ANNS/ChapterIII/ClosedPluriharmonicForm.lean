module

public import ANNS.ChapterIII.PluriharmonicDifferential
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-! # ANNS III.2.77. A pluriharmonic function has a closed (1,0)-differential. It has a primitive on a convex open set. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E} {U : Set E} {n m : ℕ}

def Closed (f : E → ℂ) (x : E) : Prop :=
  DifferentiableAt ℝ (form f) x ∧
  ∀ u v, fderiv ℝ (form f) x u v = fderiv ℝ (form f) x v u

theorem At.closed (h : At f x) : Closed f x := by
  refine ⟨(del_smooth h.1).differentiableAt (by simp),fun u v ↦ ?_⟩
  have he := (h.2 u v).trans (h.2 v u).symm
  rw [levi_formula h.1,levi_formula h.1,second_symm h.1 v u,second_symm h.1 (I • v) (I • u),
    second_symm h.1 (I • u) v,second_symm h.1 (I • v) u] at he
  rw [form_second h.1,form_second h.1,fderiv_D h.1,fderiv_D h.1,second_symm h.1 v u]
  linear_combination -he

/-- A primitive of ∂f in the real de Rham complex with complex coefficients. -/
def Primitive (U : Set E) (f g : E → ℂ) : Prop :=
  ∀ z ∈ U, HasFDerivAt g (form f z) z

theorem Primitive.complex (h : Primitive U f g) (hx : x ∈ U) : HasFDerivAt g (del f x) x :=
  hasFDerivAt_of_restrictScalars ℝ (h x hx) rfl

theorem On.primitive (h : On U f) (ho : IsOpen U) (hc : Convex ℝ U) :
    ∃ g, Primitive U f g :=
  hc.exists_forall_hasFDerivAt_of_fderiv_symmetric ho
    («ω» := form f) (fun x hx ↦ (h x hx).closed.1.differentiableWithinAt)
    (fun x hx ↦ (h x hx).closed.2)

theorem Primitive.analytic {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B]
    {U : Set B} {f g : B → ℂ} (h : Primitive U f g) (ho : IsOpen U) :
    AnalyticOnNhd ℂ g U :=
  Oka.Cauchy.analyticOnNhd_of_differentiableOn ho
    (fun _ hx ↦ (h.complex hx).differentiableAt.differentiableWithinAt)

end ANNS.ChapterIII.Pluriharmonic
