module

public import ANNS.ChapterIII.SiuScaleBarrier
public import ANNS.ChapterIII.SliceCoordinates

/-! # ANNS III.2.103. Closed balls parametrized by auxiliary complex coordinates. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1960000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
open ComplexTangent ComplexGeometry ComplexGeometry.Slice
open scoped ENNReal
variable {n k : ℕ} {U : Set (H n)} {x y z : H n} {v : H (n+k)}
    {u : H n → WithBot ℝ} {d t : ℝ}

/-- The radius uses the sup norm of all k auxiliary coordinates. -/
def fiber (n k : ℕ) (v : H (n+k)) : Set (H n) :=
  closedBall (first n k v) ‖last n k v‖

def domain (k : ℕ) (U : Set (H n)) : Set (H (n+k)) := {v | fiber n k v ⊆ U}

theorem incl_domain : incl n k x ∈ domain k U ↔ x ∈ U := by
  simp [domain,fiber]

theorem first_bound (v : H (n+k)) : ‖first n k v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (i.castAdd k)

theorem last_bound (v : H (n+k)) : ‖last n k v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm v (Fin.natAdd n i)

theorem first_distance (x : H n) (v : H (n+k)) :
    dist (first n k v) x ≤ dist v (incl n k x) := by
  simpa only [dist_eq_norm,map_sub,first_incl] using first_bound (v - incl n k x)

theorem radius_bound (x : H n) (v : H (n+k)) :
    ‖last n k v‖ ≤ dist v (incl n k x) := by
  simpa only [dist_eq_norm,map_sub,last_incl,sub_zero] using last_bound (v - incl n k x)

theorem fiber_near (hv : v ∈ closedBall (incl n k x) r) :
    fiber n k v ⊆ closedBall x (2*r) := by
  intro z hz
  rw [mem_closedBall]
  exact (dist_triangle z (first n k v) x).trans (by
    linarith [mem_closedBall.mp hz,radius_bound x v,first_distance x v,mem_closedBall.mp hv])

/-- Every unit direction and every auxiliary component give a holomorphic
selection of the ball, including where the radius vanishes. -/
def step (i : Fin k) (b : H n) : H (n+k) →L[ℂ] H n :=
  first n k + ((ContinuousLinearMap.proj i).comp (last n k)).smulRight b

theorem step_apply (i : Fin k) (b : H n) (v : H (n+k)) :
    step i b v = first n k v + last n k v i • b := rfl

theorem step_mem (i : Fin k) (hb : y ∈ closedBall (0:H n) 1) (v : H (n+k)) :
    step i y v ∈ fiber n k v := by
  rw [fiber,mem_closedBall_iff_norm,step_apply,add_sub_cancel_left,norm_smul]
  have h : ‖y‖ ≤ 1 := by simpa using mem_closedBall_iff_norm.mp hb
  exact (mul_le_of_le_one_right (norm_nonneg _) h).trans (norm_le_pi_norm _ i)

theorem step_exists [NeZero k] (hy : y ∈ fiber n k v) :
    ∃ i : Fin k, ∃ b ∈ closedBall (0:H n) 1, step i b v = y := by
  obtain ⟨i,-,hi⟩ := Finset.univ.exists_max_image (fun i => ‖last n k v i‖)
    Finset.univ_nonempty
  have hl : ‖y-first n k v‖ ≤ ‖last n k v i‖ :=
    (mem_closedBall_iff_norm.mp hy).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      (fun j => hi j (Finset.mem_univ _)))
  by_cases he : last n k v i = 0
  · rw [he,norm_zero] at hl
    have hl := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hl (norm_nonneg _)))
    exact ⟨i,0,mem_closedBall_self zero_le_one,by simp [step_apply,hl]⟩
  refine ⟨i,(last n k v i)⁻¹ • (y-first n k v),?_,?_⟩
  · rw [mem_closedBall_iff_norm,sub_zero,norm_smul,norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.mpr he),mul_one]
    exact hl
  rw [step_apply,smul_inv_smul₀ he,add_sub_cancel]

end ANNS.ChapterIII.SiuLevels

