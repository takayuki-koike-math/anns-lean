module

public import ANNS.ChapterIII.TubeConvexity
public import ANNS.ChapterIII.StrictLogSumExp
public import ANNS.ChapterIII.PluriharmonicParts

/-! # ANNS III.2.85. A smooth strict function from pluriharmonic coordinates. The zero-dimensional case is included. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Chain

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

open Strict ANNS

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : H n → E} {χ : E → ℝ}

open ANNS.ChapterIII.Gradient.Complexification

variable {G : H n → R m} {q : R m → ℝ} {p : R m} {D₀ : Set (R m)}

theorem real_coordinate (j : Fin m) (z : H m) :
    Pluriharmonic.At (fun w ↦ ((w j).re : ℂ)) z :=
  (holomorphic ((ContinuousLinearMap.proj j : H m →L[ℂ] ℂ).analyticAt z)).re

def potential (z : H m) := Real.log (1 + ∑ i,Real.exp (z i).re)

theorem smooth_potential : ContDiff ℝ ∞ (potential (m := m)) := by
  have h : ∀ i : Fin m,ContDiff ℝ ∞ (fun z : H m ↦ (z i).re) :=
    fun i ↦ Complex.reCLM.contDiff.comp (contDiff_apply ℝ (fun _ : Fin m ↦ ℂ) i)
  exact (contDiff_const.add (ContDiff.sum (fun i _ ↦ (h i).exp))).log
    (fun z ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
      (Finset.sum_nonneg (fun _ _ ↦ (Real.exp_pos _).le))))

theorem strict_potential :
    StrictOn (univ : Set (H m)) (Plane.ofReal potential) := by
  cases m with
  | zero =>
    intro x _
    apply (strict_at (x := x) (smooth_potential.of_le (by simp)).contDiffAt).mpr
    exact fun v hv ↦ (hv (Subsingleton.elim _ _)).elim
  | succ m =>
    have hc : ContDiffOn ℝ 2 (LogSumExp.logSumExp (ι := Fin (m+1)) 1) univ :=
      ((LogSumExp.contDiff_logSumExp (by norm_num)).of_le (by simp)).contDiffOn
    exact (tube_strict isOpen_univ hc).mpr (fun p _ ↦ ChapterI.mini_exercise_4_10_ii p)

end ANNS.ChapterIII.Plurisubharmonic.Chain
