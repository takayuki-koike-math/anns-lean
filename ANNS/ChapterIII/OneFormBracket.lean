module

public import ANNS.ChapterIII.SecondChain
public import Mathlib.Analysis.Calculus.DifferentialForm.VectorField

/-! # ANNS III.1.16. Exterior derivative of a one-form on vector fields -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 550000

namespace ANNS.ChapterIII.Cartesian

open Matrix VectorField Set Filter Asymptotics Metric
open scoped Topology ContDiff Classical

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : E → F} {x : E} {U V : E → E}

def asOne (L : E →L[ℝ] F) : E [⋀^Fin 1]→L[ℝ] F :=
  ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1) L

theorem asOne_apply (L : E →L[ℝ] F) (v : Fin 1 → E) : asOne L v = L (v 0) := rfl

theorem bracket_one {a : E → E →L[ℝ] F} (ha : DifferentiableAt ℝ a x)
    (hU : DifferentiableAt ℝ U x) (hV : DifferentiableAt ℝ V x) :
    extDeriv (asOne ∘ a) x ![U x,V x] =
      fderiv ℝ (fun z ↦ a z (V z)) x (U x) - fderiv ℝ (fun z ↦ a z (U z)) x (V x)
        - a x (lieBracket ℝ U V x) := by
  have hf : DifferentiableAt ℝ (asOne ∘ a) x :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := F) (0 : Fin 1)
      |>.differentiableAt).comp x ha
  have h : ∀ i, DifferentiableAt ℝ (![U,V] i) x := by
    intro i
    fin_cases i
    · exact hU
    · exact hV
  have he := extDeriv_apply_vectorField (n := 0) (V := ![U,V]) hf h
  have hv : (fun i ↦ ![U,V] i x) = ![U x,V x] := by ext i;fin_cases i <;> rfl
  rw [hv] at he
  have ht (v : Fin 2 → E) : Fin.removeNth (1:Fin 2) v 0 = v 0 := rfl
  simp [Fin.sum_univ_two,ht,asOne_apply,sub_eq_add_neg] at he
  simpa [sub_eq_add_neg] using he

end ANNS.ChapterIII.Cartesian
