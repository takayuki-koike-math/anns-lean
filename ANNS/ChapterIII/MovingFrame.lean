module

public import ANNS.ChapterIII.MetricJet

/-! # ANNS III.1.9. First jet in a holomorphically moving frame -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

variable {F V W : H n → H n} {z : H n}

theorem diff_term (ha : Smooth a (F z)) (hF : DifferentiableAt ℂ F z)
    (hV : DifferentiableAt ℂ V z) (hW : DifferentiableAt ℂ W z) (i j : Fin n) :
    DifferentiableAt ℝ
      (fun y ↦ a (F y) i j * V y i * conj (W y j)) z :=
  (((ha.diff i j).comp z (hF.restrictScalars ℝ)).mul
    ((differentiableAt_pi.mp hV i).restrictScalars ℝ)).mul (smooth_conj ((differentiableAt_pi.mp hW j).restrictScalars ℝ))

theorem D_frame (ha : Smooth a (F z)) (hF : DifferentiableAt ℂ F z)
    (hV : DifferentiableAt ℂ V z) (hW : DifferentiableAt ℂ W z) (u : H n) :
    D (fun y ↦ h (a (F y)) (V y) (W y)) z u =
      jet a (F z) (fderiv ℂ F z u) (V z) (W z) +
      h (a (F z)) (fderiv ℂ V z u) (W z) := by
  simp only [hs,jet_components,← Finset.sum_add_distrib]
  rw [D_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [D_sum (diff_term ha hF hV hW i)]
    apply Finset.sum_congr rfl
    intro j _
    refine (D_term (a := (fun b ↦ a b i j) ∘ F)
      ((ha.diff i j).comp z (hF.restrictScalars ℝ)) (differentiableAt_pi.mp hV i) (differentiableAt_pi.mp hW j) u).trans ?_
    rw [D_chain (ha.diff i j) hF,fderiv_apply hV]
    rfl
  · intro i
    exact DifferentiableAt.fun_sum fun j _ ↦ diff_term ha hF hV hW i j

theorem D_h (ha : Smooth a x) (u v w : H n) :
    D (fun y ↦ h (a y) v w) x u = jet a x u v w := by
  have he := D_frame (F := id) (V := fun _ ↦ v) (W := fun _ ↦ w) (z := x)
    ha differentiableAt_id (differentiableAt_const _) (differentiableAt_const _) u
  simpa [h_matrix] using he

theorem real_h (ha : Smooth a x) (hr : RealNear a x) (u v w : H n) :
    fderiv ℝ (fun y ↦ h (a y) v w) x u = jet a x u v w + conj (jet a x u w v) := by
  have he : (fun y ↦ h (a y) v w) =ᶠ[𝓝 x] fun y ↦ conj (h (a y) w v) :=
    hr.mono fun _ hy ↦ h_symm hy w v
  rw [real_deriv,D_h ha]
  congr 1
  have hb : Db (fun y ↦ h (a y) v w) x u = Db (fun y ↦ conj (h (a y) w v)) x u := by
    rw [Db,Db,he.fderiv_eq]
  rw [hb,Db_conj ((ha.h _ _).differentiableAt (by simp)),D_h ha]

end ANNS.ChapterIII.NormalCoordinates
