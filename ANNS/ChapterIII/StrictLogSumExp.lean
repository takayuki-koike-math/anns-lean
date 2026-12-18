module

public import ANNS.ChapterIII.LeviMultiPositive
public import ANNS.ChapterI.LogSumExp

/-! # ANNS III.2.85. Both functions of Mini-Exercise I.4.10 preserve strict plurisubharmonicity. The partials are positive separately. -/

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

open ANNS.LogSumExp

variable [NeZero m] {c : ℝ}

theorem monotone_log (hc : 0 ≤ c) : Monotone (logSumExp (ι := Fin m) c) := by
  intro a b h
  exact Real.log_le_log (add_pos_of_nonneg_of_pos hc (sumExp_pos a))
    (add_le_add_right (Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (h i)) _)

theorem log_partial (hc : 0 ≤ c) (p : R m) (i : Fin m) :
    coeff (logSumExp c) p i = Real.exp (p i) / (c + sumExp p) := by
  rw [coeff,← ray_deriv ((contDiff_logSumExp hc).differentiable (by simp) p),
    deriv_logSumExp_line hc]
  simp [first,basis,Pi.single_apply]

theorem log_partial_pos (hc : 0 ≤ c) (p : R m) (i : Fin m) :
    0 < coeff (logSumExp c) p i := by
  rw [log_partial hc]
  exact div_pos (Real.exp_pos _) (add_pos_of_nonneg_of_pos hc (sumExp_pos p))

theorem strict_log (hc : 0 ≤ c) (hu : IsOpen U) (hg : ContDiffOn ℝ 2 G U)
    (hp : ∀ i,StrictOn U (Plane.ofReal (component G i))) :
    StrictOn U (Plane.ofReal (logSumExp c ∘ G)) :=
  strict_multi hu hg hp isOpen_univ ((contDiff_logSumExp hc).of_le (by simp)).contDiffOn
    (convex_logSumExp hc) ((monotone_log hc).monotoneOn _) (mapsTo_univ _ _)
    fun x _ ↦ Finset.sum_pos (fun i _ ↦ log_partial_pos hc (G x) i) Finset.univ_nonempty

theorem mini_4_10 (hu : IsOpen U) (hg : ContDiffOn ℝ 2 G U)
    (hp : ∀ i,StrictOn U (Plane.ofReal (component G i))) :
    StrictOn U (Plane.ofReal (fun x ↦ Real.log (∑ i, Real.exp (G x i)))) ∧
    StrictOn U (Plane.ofReal (fun x ↦ Real.log (1 + ∑ i,Real.exp (G x i)))) := by
  refine ⟨?_,strict_log (by norm_num : (0:ℝ) ≤ 1) hu hg hp⟩
  simpa [logSumExp,sumExp,Function.comp_def] using strict_log (c := 0) le_rfl hu hg hp

end ANNS.ChapterIII.Plurisubharmonic.Chain
