module

public import ANNS.ChapterIII.StrictPsh

/-! # ANNS III.2.85. Strict positivity of the complex Hessian and of the associated real (1,1)-form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Strict

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open OneOne Hypersurface Levi Jet ComplexTangent Wirtinger Pluriharmonic
open scoped ComplexOrder ComplexConjugate Matrix

variable {m n : ℕ} {U V : Set (H n)} {W : Set (H m)} {x y v : H n}
  {f g : H n → ℝ} {u w : H n → WithBot ℝ} {s t r ε : ℝ}

theorem c2_near (hf : ContDiffAt ℝ 2 f x) :
    ∃ U : Set (H n), IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ 2 f U := by
  obtain ⟨V,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp (hf.eventually (by simp))
  exact ⟨V,ho,hx,fun _ hy ↦ (hs hy).contDiffWithinAt⟩

theorem square_c2 : ContDiff ℝ 2 (square (n := n)) := smooth_square.of_le (by simp)

theorem strict_iff_at (hf : ContDiffAt ℝ 2 f x) :
    StrictAt (Plane.ofReal f) x ↔ (matrix f x).PosDef := by
  obtain ⟨U,ho,hx,hf'⟩ := c2_near hf
  constructor
  · rintro ⟨V,hv,hy,ε,he,hp⟩
    rw [shift_real,← sub_eq_add_neg] at hp
    have hs : ContDiffOn ℝ 2 (ε • square (n := n)) U := smul_on square_c2.contDiffOn _
    have h : ContDiffOn ℝ 2 (f - ε • square) (V ∩ U) := (hf'.sub hs).mono inter_subset_right
    have hl : (matrix (f - ε • square) x).PosSemidef :=
      (proposition_2_81 (hv.inter ho) h).mp (hp.mono inter_subset_left) _ ⟨hy,hx⟩
    rw [matrix_sub hf (hs.contDiffAt (ho.mem_nhds hx)),matrix_smul square_c2.contDiffAt] at hl
    have ht := Matrix.PosDef.posSemidef_add hl ((square_positive x).smul he)
    rwa [sub_add_cancel] at ht
  intro hp
  obtain ⟨V,hv,hy,_,ε,he,h⟩ := small_perturb ho hf' square_c2.contDiffOn hx hp
  refine ⟨V,hv,hy,ε/2,half_pos he,?_⟩
  rw [shift_real,← sub_eq_add_neg]
  exact h _ (by rw [abs_of_pos (half_pos he)]; linarith)

theorem strict_iff (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    StrictOn U (Plane.ofReal f) ↔ ∀ x ∈ U,(matrix f x).PosDef :=
  forall_congr' fun _ ↦ forall_congr' fun hx ↦ strict_iff_at (hf.contDiffAt (ho.mem_nhds hx))

theorem strict_square (U : Set (H n)) : StrictOn U (Plane.ofReal square) :=
  fun x _ ↦ (strict_iff_at square_c2.contDiffAt).mpr (square_positive x)

open ComplexGeometry Bidegree

theorem strict_form (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    StrictOn U (Plane.ofReal f) ↔ ∀ x ∈ U,Fundamental.Positive (ppForm singleRow (matrix f x)) := by
  simp only [strict_iff ho hf,Fundamental.positive_iff]

end ANNS.ChapterIII.Plurisubharmonic.Strict
