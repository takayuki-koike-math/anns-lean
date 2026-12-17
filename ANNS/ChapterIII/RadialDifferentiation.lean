module

public import ANNS.ChapterIII.RadialAverages

/-! # ANNS III.2.22. Differentiation through radial averaging -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

namespace Radial
open ExteriorAlgebra

open MeasureTheory
variable {b : H n} (h : StarConvex ℝ b (U : Set (H n)))

include h in
theorem integrand_d (k : ℕ) (f : Scalar U) (u : H n) (hx : x ∈ U)
    {t : ℝ} (ht : t ∈ uIcc (0 : ℝ) 1) :
    fderiv ℝ (fun z ↦ integrand b k f z t) x u =
      integrand b (k+1) (direction U u f) x t := by
  have hp := path_mem h hx ht
  have hs : HasFDerivAt (fun z ↦ path b z t)
      (t • ContinuousLinearMap.id ℝ (H n)) x :=
    (((hasFDerivAt_id x).sub_const b).const_smul t).const_add b
  have hd := ((scalar_diff f hp).hasFDerivAt.comp x hs).const_smul (t^k)
  change fderiv ℝ ((t^k) • (f.val ∘ fun z ↦ path b z t)) x u = _
  rw [hd.fderiv,integrand,(direction_eq f u hp).eq_of_nhds]
  change t^k • (fderiv ℝ f.val (path b x t) (t • u)) = _
  rw [map_smul,smul_smul,pow_succ]

theorem direction_mean (k : ℕ) (f : Scalar U) (u : H n) :
    direction U u (mean h k f) = mean h (k+1) (direction U u f) := by
  apply scalar_ext
  intro z hz
  rw [(direction_eq _ _ hz).eq_of_nhds,(mean_eq h k f hz).fderiv_eq,
    (mean_eq h _ _ hz).eq_of_nhds]
  have hc := (integrand_smooth h k f).of_le (show 1 ≤ (∞ : WithTop ℕ∞) by simp)
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := MeasureTheory.volume) (U.isOpen.mem_nhds hz) hc
  have hD : ContinuousOn (fun t ↦ fderiv ℝ (fun y ↦ integrand b k f y t) z)
      (uIcc (0 : ℝ) 1) :=
    (hc.fderiv_left U.isOpen (n := 0)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ ht ↦ ⟨hz,ht⟩)
  let L := ContinuousLinearMap.apply ℝ ℂ u
  rw [hd.fderiv]
  refine (L.intervalIntegral_comp_comm hD.intervalIntegrable).symm.trans ?_
  exact intervalIntegral.integral_congr (fun _ ht ↦ integrand_d h k f u hz ht)

theorem diff_mean (k : ℕ) (f : Scalar U) (i : Fin (n+n)) :
    diff U i (mean h k f) = mean h (k+1) (diff U i f) := by
  refine Fin.addCases (m := n) (n := n) ?_ ?_ i <;> intro j <;>
    simp only [diff,Fin.append_left,Fin.append_right,partialOp_apply,direction_mean,
      map_add,map_smul]

end Radial

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
