module

public import ANNS.ChapterIII.PerezQuadratic
public import ANNSUedaBridge.HermanCircleCases

/-! # ANNS III.3.24. A single arithmetic hypothesis for both linearizations. -/

@[expose] public section
noncomputable section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical ENNReal
namespace ANNS.ChapterIII.Dynamics.Perez

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false


open Polynomial
variable {θ : ℝ}

/-- Clear the denominators in the monic equation in the definition of
`RealQuadratic`. This supplies exactly the arithmetic hypothesis of III.3.5. -/
theorem RealQuadratic.polynomial (q : RealQuadratic θ) :
    ∃ P : Polynomial ℤ, P.natDegree = 2 ∧ aeval θ P = 0 := by
  obtain ⟨b,c,e⟩ := q.2
  have hb : (b.den : ℤ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have hc : (c.den : ℤ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  refine ⟨C ((b.den : ℤ) * c.den) * X^2 + C (b.num * (c.den:ℤ)) * X +
    C (c.num * (b.den:ℤ)), natDegree_quadratic (mul_ne_zero hb hc), ?_⟩
  have hb' : (b.den : ℝ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have hc' : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_ne_zero
  rw [Rat.cast_def b,Rat.cast_def c] at e
  field_simp at e
  simp
  linear_combination e

/-- Chapter I supplies the Diophantine estimate for the same angle. -/
theorem RealQuadratic.diophantine (q : RealQuadratic θ) : ANNS.ChapterI.Diophantine θ := by
  obtain ⟨P,hP,e⟩ := q.polynomial
  have hn : P ≠ 0 := by intro h; simp [h] at hP
  exact ANNS.ChapterI.diophantine_of_algebraic_irrational q.1 ⟨P,hn,e⟩

end ANNS.ChapterIII.Dynamics.Perez
