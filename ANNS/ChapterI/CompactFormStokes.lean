module

public import ANNS.ChapterI.BoxFormStokes

/-! # Compactly supported Stokes on the full coordinate space

An enclosing box is constructed from compactness of the support. The actual
form vanishes on every face; the exterior derivative vanishes outside the box
by its proved locality. No integrability or boundary identity is an input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.BoxFormStokes

variable {n : ℕ}

theorem exists_support_coordinate_bound (η : Model n → Form n) (hη : HasCompactSupport η) :
    ∃ r : ℝ,0 < r ∧ ∀ x ∈ tsupport η,∀ i : Fin (n+1),|x i| < r := by
  obtain ⟨r,hr,hsub⟩ := hη.isBounded.subset_ball_lt 0 (0 : Model n)
  refine ⟨r,hr,fun x hx i ↦ ?_⟩
  have hnorm : ‖x‖ < r := by simpa only [Metric.mem_ball,dist_zero_right] using hsub hx
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i).trans_lt hnorm

theorem form_zero_of_coordinate_bound (η : Model n → Form n) {r : ℝ}
    (hη : ∀ x ∈ tsupport η,∀ i : Fin (n+1),|x i| < r)
    {x : Model n} (i : Fin (n+1)) (hx : r ≤ |x i|) : η x=0 := by
  by_contra hn
  exact not_lt_of_ge hx (hη x (subset_tsupport η hn) i)

theorem extDeriv_zero_outside_box (η : Model n → Form n) {r : ℝ}
    (hη : ∀ x ∈ tsupport η,∀ i : Fin (n+1),|x i| < r)
    {x : Model n} (hx : x ∉ Icc (fun _ ↦ -r) (fun _ ↦ r)) : extDeriv η x=0 := by
  by_contra hn
  have hs := ExteriorDerivative.tsupport_extDeriv_subset (Model n) ℂ n η
    (subset_tsupport (extDeriv η) hn)
  exact hx ⟨fun i ↦ (abs_lt.mp (hη x hs i)).1.le,fun i ↦ (abs_lt.mp (hη x hs i)).2.le⟩

theorem compact_stokes (η : Model n → Form n) (hη : ContDiff ℝ ∞ η)
    (hK : HasCompactSupport η) :
    (∫ x,extDeriv η x (frame n))=0 := by
  obtain ⟨r,hr,hbound⟩ := exists_support_coordinate_bound η hK
  have hupper (i : Fin (n+1)) (y : Fin n → ℝ) : η (i.insertNth r y)=0 :=
    form_zero_of_coordinate_bound η hbound i (by simp [abs_of_pos hr])
  have hlower (i : Fin (n+1)) (y : Fin n → ℝ) : η (i.insertNth (-r) y)=0 :=
    form_zero_of_coordinate_bound η hbound i (by simp [abs_of_pos hr])
  have HI : (∫ x in Icc (fun _ : Fin (n+1) ↦ -r) (fun _ ↦ r),
      extDeriv η x (frame n))=∫ x,extDeriv η x (frame n) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
      rw [extDeriv_zero_outside_box η hbound hx]; rfl)
  rw [← HI,stokes_global n η hη _ _ (fun _ ↦ by linarith)]
  simp [boundaryIntegral,hupper,hlower]

theorem contDiff_of_support_subset (η : Model n → Form n) {U : Set (Model n)}
    (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U) (hsub : tsupport η ⊆ U) :
    ContDiff ℝ ∞ η := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport η
  · exact hη.contDiffAt (hU.mem_nhds (hsub hx))
  · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hx)

theorem compact_stokes_on (η : Model n → Form n) {U : Set (Model n)}
    (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U) (hK : HasCompactSupport η)
    (hsub : tsupport η ⊆ U) : (∫ x,extDeriv η x (frame n))=0 :=
  compact_stokes η (contDiff_of_support_subset η hU hη hsub) hK

end ANNS.BoxFormStokes
