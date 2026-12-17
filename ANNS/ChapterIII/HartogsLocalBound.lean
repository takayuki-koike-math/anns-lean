module

public import ANNS.ChapterIII.HartogsEnlarge
public import ANNS.ChapterIII.HartogsBaire

/-! # ANNS III.1.18. Local boundedness with a finite-dimensional complex parameter -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f : E → ℂ → ℂ} {r R M : ℝ}

abbrev Directions (E : Type) [NormedAddCommGroup E] := ↥(closedBall (0:E) 1)

omit [FiniteDimensional ℂ E] in
theorem direction_mem {a : E} (v : Directions E) {w : ℂ} (hw : w ∈ ball (0:ℂ) r) :
    a + w • v.val ∈ ball a r := by
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul]
  have hv : ‖v.val‖ ≤ 1 := by rw [← dist_zero_right v.val];exact v.property
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg w) hv)
    (by simpa [mem_ball] using hw)

omit [FiniteDimensional ℂ E] in
theorem exists_direction (hR : 0 < R) {x a : E} (ha : a ∈ ball 0 (R/8))
    (hx : x ∈ ball 0 (R/8)) : ∃ v : Directions E, a + ((R/4:ℝ) : ℂ) • v.val = x := by
  let t : ℂ := ((R/4:ℝ) : ℂ)
  have ht : ‖t‖ = R/4 := by rw [show t = _ from rfl,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < R/4)]
  have hn : t ≠ 0 := norm_ne_zero_iff.mp (by rw [ht];positivity)
  have hm : t⁻¹ • (x-a) ∈ closedBall (0:E) 1 := by
    rw [mem_closedBall,dist_zero_right,norm_smul,norm_inv,ht,
      inv_mul_le_iff₀ (by positivity : 0 < R/4),mul_one]
    rw [mem_ball,dist_zero_right] at hx ha
    linarith [norm_sub_le x a]
  exact ⟨⟨_,hm⟩,by change a + t • t⁻¹ • (x-a) = x;rw [smul_inv_smul₀ hn,add_sub_cancel]⟩

/-- A single centre obtained by Baire and all unit directions suffice. Only
the scalar subharmonic lemma I.9.7(ii) is needed, even when dim E > 1. -/
theorem local_bound (hR : 0 < R) (hr : 0 < r)
    (hh : ∀ w ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun z ↦ f z w) (ball 0 R))
    (hv : ∀ z ∈ ball (0:E) R, DifferentiableOn ℂ (f z) (ball 0 r)) :
    ∃ C : ℝ, ∀ x ∈ ball (0:E) (R/8), ∀ w ∈ ball (0:ℂ) (r/4), ‖f x w‖ ≤ C := by
  let _ := FiniteDimensional.proper ℂ E
  let _ : Nonempty (Directions E) := ⟨⟨0,mem_closedBall_self zero_le_one⟩⟩
  have hsmall : ball (0:E) (R/8) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hw' : closedBall (0:ℂ) (r/2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  obtain ⟨a,ha,δ,hδ,haδ,M,hM⟩ := baire_box (f := f) isOpen_ball
    (nonempty_ball.mpr (by positivity : 0 < R/8)) (isCompact_closedBall (0:ℂ) (r/2))
    (fun w hw ↦ (hh w (hw' hw)).continuousOn.mono hsmall)
    (fun z hz ↦ (hv z (hsmall hz)).continuousOn.mono hw')
  let G (v : Directions E) (z w : ℂ) := f (a + w • v.val) z
  let ε := min δ (R/2)
  have hε : 0 < ε := lt_min hδ (by positivity)
  have hvsmall (v : Directions E) {w : ℂ} (hw : w ∈ ball 0 ε) :
      a + w • v.val ∈ ball a δ := direction_mem v (ball_subset_ball (min_le_left _ _) hw)
  have ht (v : Directions E) {w : ℂ} (hw : w ∈ ball 0 (R/2)) :
      a + w • v.val ∈ closedBall 0 (R*3/4) := by
    have hvw := direction_mem (a := a) v hw
    rw [mem_ball] at ha hvw
    rw [mem_closedBall]
    linarith [dist_triangle (a + w • v.val) a 0]
  have hu : closedBall (0:E) (R*3/4) ⊆ ball 0 R := closedBall_subset_ball (by linarith)
  have hd (v : Directions E) (w) (hw : w ∈ ball (0:ℂ) ε) :
      DifferentiableOn ℂ (fun z ↦ G v z w) (ball 0 (r/2)) :=
    (hv _ (hsmall (haδ (hvsmall v hw)))).mono (ball_subset_ball (half_lt_self hr).le)
  have hg (v : Directions E) (z : ℂ) (hz : z ∈ ball 0 (r/2)) :
      DifferentiableOn ℂ (G v z) (ball 0 (R/2)) :=
    (hh z (hw' (ball_subset_closedBall hz))).comp (f := fun w : ℂ ↦ a + w • v.val)
      (by fun_prop) (fun _ hw ↦ hu (ht v hw))
  have hp (z : ℂ) (hz : z ∈ ball 0 (r/2)) :
      ∃ C : ℝ, ∀ v, ∀ w ∈ ball (0 : ℂ) (R/2), ‖G v z w‖ ≤ C := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) (R*3/4)).exists_bound_of_continuousOn
      ((hh z (hw' (ball_subset_closedBall hz))).continuousOn.mono hu)
    exact ⟨C,fun v w hw ↦ hC _ (ht v hw)⟩
  have ht0 : ‖((R/4:ℝ) : ℂ)‖ < R/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < R/4)];linarith
  obtain ⟨C,hC⟩ := enlarge hε (min_le_right _ _) (by linarith : r/4 < r/2) hd hg
    (fun v z hz w hw ↦ hM _ (hvsmall v hw) z (ball_subset_closedBall hz)) hp ht0
  refine ⟨C,?_⟩
  intro x hx w hw
  obtain ⟨v,hv⟩ := exists_direction hR ha hx
  rw [← hv]
  exact hC v w hw

end ANNS.ChapterIII.Hartogs
