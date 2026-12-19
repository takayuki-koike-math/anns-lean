module

public import ANNS.ChapterIII.AxisDirac

/-! # ANNS III.2.101. Disintegration along either coordinate for the two chart currents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction

open ComplexTangent TopologicalSpace Filter Set MeasureTheory
open Atlas.Paired (Model)
open Bidegree Frame Positivity Plurisubharmonic
open scoped ComplexConjugate Classical ComplexOrder Matrix TensorProduct Topology ContDiff
open ANNS.ChapterIII.Jacobian

variable {n p q k : ℕ} {Ω U V : Opens (H n)} {u v : H n → WithBot ℝ}
    {W : Opens (H p)} {F : H p → H n}

namespace Axes

open PotentialCurrent Poles Hypersurface
open scoped Laplacian
variable {i j : Fin 2}

open OneOne Plurisubharmonic.Representation

theorem ray_other (he : i ≠ j) (s : ℂ) : ray j s i = 0 := other_embed he _

theorem tangent_e (i : Fin 2) : tangent i = e i := by
  funext j
  by_cases he : j = i
  · subst j
    rw [tangent,coord_embed]
    simp [e]
  rw [tangent,other_embed he]
  simp [e,he]

def fiber (i j : Fin 2) (s : ℂ) := Plurisubharmonic.line (ray j s) (e i)

theorem fiber_eq (i j : Fin 2) (s t : ℂ) :
    fiber i j s t = ray j s + ray i t := by
  rw [fiber,Plurisubharmonic.line,ray_eq i,tangent_e,Plurisubharmonic.line,zero_add]

theorem fiber_fst (he : i ≠ j) (s t : ℂ) : fiber i j s t i = t := by
  rw [fiber_eq,Pi.add_apply,ray_apply,ray_other he,zero_add]

theorem fiber_snd (he : i ≠ j) (s t : ℂ) : fiber i j s t j = s := by
  rw [fiber_eq,Pi.add_apply,ray_apply,ray_other he.symm,add_zero]

theorem fiber_zero (i j : Fin 2) (s : ℂ) : fiber i j s 0 = ray j s := by
  rw [fiber_eq,ray_zero,add_zero]

theorem fubini (he : i ≠ j) {f : H 2 → ℂ} (hf : Integrable f MeasureTheory.volume) :
    (∫ z, f z) = ∫ s : ℂ, ∫ t : ℂ, f (fiber i j s t) := by
  have hm := (volume_preserving_finTwoArrow ℂ).symm
  let g := f ∘ (MeasurableEquiv.finTwoArrow (α := ℂ)).symm
  have hg : Integrable g ((MeasureTheory.volume : Measure ℂ).prod MeasureTheory.volume) :=
    (hm.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hf
  refine (hm.integral_comp' f).symm.trans ?_
  fin_cases i <;> fin_cases j <;> try contradiction
  · refine (integral_prod_symm g hg).trans ?_
    congr 1
    funext s
    congr 1
    funext t
    apply congrArg f
    funext k
    fin_cases k
    · exact (fiber_fst zero_ne_one s t).symm
    exact (fiber_snd zero_ne_one s t).symm
  · refine (integral_prod g hg).trans ?_
    congr 1
    funext s
    congr 1
    funext t
    apply congrArg f
    funext k
    fin_cases k
    · exact (fiber_snd one_ne_zero s t).symm
    exact (fiber_fst one_ne_zero s t).symm

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Restriction
