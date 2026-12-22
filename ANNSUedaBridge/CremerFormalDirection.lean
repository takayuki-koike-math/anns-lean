module

public import ANNSUedaBridge.CremerFormalTerms

/-! # ANNS III.3.14. Changing the direction of the formal conjugacy preserves positive radius. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Schroeder
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension
open scoped ENNReal
variable {θ A r : ℝ} {d j n : ℕ} {μ : ℂ} {p q t : Series} {b : ℕ → ℂ}
  {f g h : ℂ → ℂ} {P : Polynomial ℂ} {H : Germ}
theorem inverse_of_positive (z : q.coeff 0 = 0) (e : t.coeff 1 = 1)
    (g : t.comp q = FormalMultilinearSeries.id ℂ ℂ 0) (r : 0 < t.radius) :
    0 < q.radius := by
  let i := ContinuousLinearEquiv.refl ℂ ℂ
  have h : t 1 = (continuousMultilinearCurryFin1 ℂ ℂ ℂ).symm i := by
    ext
    rw [FormalMultilinearSeries.apply_eq_prod_smul_coeff,e,smul_eq_mul,mul_one,
      Fin.prod_univ_one]
    rfl
  have k : t.leftInv i 0 = q := by
    calc
      _ = (t.leftInv i 0).comp (FormalMultilinearSeries.id ℂ ℂ 0) := by simp
      _ = (t.leftInv i 0).comp (t.comp q) := by rw [g]
      _ = ((t.leftInv i 0).comp t).comp q := by
        rw [FormalMultilinearSeries.comp_assoc]
      _ = (FormalMultilinearSeries.id ℂ ℂ 0).comp q := by rw [t.leftInv_comp i 0 h]
      _ = q := by
        have y : q 0 0 = 0 := (congrArg (q 0) (Subsingleton.elim _ _)).trans z
        simpa only [y] using q.id_comp 0
  rw [← k]
  exact FormalMultilinearSeries.radius_leftInv_pos_of_radius_pos r h
end Schroeder
end
end ANNS.ChapterIII.Dynamics
