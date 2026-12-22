module

public import ANNS.ChapterIII.KodairaLeviSlice
public import ANNS.ChapterIII.LogSumPoles

/-! # ANNS III.2.136. The smooth joint kernel for moving logarithmic poles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

variable {p z : H n} {t : ℂ} {α : ℝ}


def logarithm (p : H n) (t : ℂ) (z : H n) : ℝ :=
  Real.log (‖t‖ ^ 2 + Strict.square (z-p))

theorem log_arg (h : t ≠ 0 ∨ z ≠ p) :
    0 < ‖t‖ ^ 2 + Strict.square (z-p) := by
  rcases h with h|h
  · exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr h) _) (FubiniStudy.sq_nonneg _)
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (FubiniStudy.sq_pos (sub_ne_zero.mpr h))

theorem logarithm_joint (h : t ≠ 0 ∨ z ≠ p) :
    ContDiffAt ℝ ∞ (fun y : H n × H n × ℂ => logarithm y.2.1 y.2.2 y.1) (z,p,t) := by
  have ha : ContDiff ℝ ∞ (fun t : ℂ => ‖t‖ ^ 2) := by
    exact (contDiff_id : ContDiff ℝ ∞ (id : ℂ → ℂ)).norm_sq ℂ
  exact ((ha.contDiffAt.comp _ (contDiffAt_snd.comp _ contDiffAt_snd)).add
    (smooth_square.contDiffAt.comp _ (contDiffAt_fst.sub
      (contDiffAt_fst.comp _ contDiffAt_snd)))).log (log_arg h).ne'

theorem logarithm_at (h : t ≠ 0 ∨ z ≠ p) :
    ContDiffAt ℝ ∞ (logarithm p t) z :=
  (logarithm_joint h).comp z (f := fun w => (w,p,t)) (contDiffAt_id.prodMk contDiffAt_const)

def coordinatesWith (p : H n) (t : ℂ) : Option (Fin n) → H n → ℂ
  | none => fun _ => t
  | some i => fun y => y i - p i

theorem logarithm_psh (p : H n) (ht : t ≠ 0) :
    Psh univ (Plane.ofReal (logarithm p t)) := by
  have ha : ∀ i, AnalyticOnNhd ℂ (coordinatesWith p t i) univ := by
    rintro (_|i) x _
    · exact analyticAt_const
    exact ((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt x).sub analyticAt_const
  refine (Poles.log_sum_psh isOpen_univ _ ha).congr isOpen_univ ?_
  intro y _
  have he : Poles.sumSq (fun i => coordinatesWith p t i y) =
      ‖t‖ ^ 2 + Strict.square (y-p) := by
    rw [Poles.sumSq,Fintype.sum_option]
    rfl
  have him : Poles.potential (fun i => coordinatesWith p t i y) =
      Plane.ofReal (logarithm p t) y := by
    rw [Poles.potential,he,ite_eq_right (log_arg (p := p) (z := y) (Or.inl ht)).ne']
    rfl
  exact him

theorem logarithm_levi (p z : H n) (ht : t ≠ 0) :
    (Strict.matrix (logarithm p t) z).PosSemidef := by
  have hs : ContDiffOn ℝ 2 (logarithm p t) univ :=
    fun _ _ => ((logarithm_at (Or.inl ht)).of_le (by simp)).contDiffWithinAt
  exact (proposition_2_81 isOpen_univ hs).mp (logarithm_psh p ht) z trivial

theorem log_levi_scaled (p z : H n) (ht : t ≠ 0) (ha : 0 ≤ α) :
    (Strict.matrix (fun w => α * logarithm p t w) z).PosSemidef := by
  change (Strict.matrix (α • logarithm p t) z).PosSemidef
  rw [matrix_smul ((logarithm_at (p := p) (z := z) (Or.inl ht)).of_le (by simp)),← Complex.coe_smul]
  exact (logarithm_levi p z ht).smul (Complex.nonneg_iff.mpr ⟨ha,rfl⟩)

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
