module

public import ANNS.ChapterII.GraphShiftExercises

/-! # ANNS II.2.3 · Koike–Ueda, Lemma 3.3, negative semidefinite reduction -/

@[expose] public section
noncomputable section
open Matrix Finset Metric
open scoped BigOperators

namespace ANNS.GraphMatrices.KU

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {A : Matrix ι ι ℝ} {r : ℝ} {x y : ι → ℝ}

/-- Rayleigh's maximum principle, without a positivity assertion about the maximizer. -/
theorem nonpos_of_greatest (hA : GraphMatrix A)
    (hr : GreatestEigenvalue A r) (hn : r ≤ 0) (u : ι → ℝ) :
    dotProduct u (A.mulVec u) ≤ 0 := by
  let E := EuclideanSpace ℝ ι
  let T := (selfAdjointMatrix A hA.isHermitian).val
  have hT : IsSelfAdjoint T := (selfAdjointMatrix A hA.isHermitian).prop
  obtain ⟨z,hz,hmax⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr (by norm_num : (0 : ℝ) ≤ 1))
    T.reApplyInnerSelf_continuous.continuousOn
  have hzn : ‖z‖ = 1 := by simpa using hz
  have hz0 : z ≠ 0 := by intro h; simp [h] at hzn
  have hv : (fun i ↦ z i) ≠ 0 := by
    intro h
    apply hz0
    ext i
    exact congrFun h i
  rw [← hzn] at hmax
  have hez := hT.hasEigenvector_of_isMaxOn hz0 hmax
  let μ : ℝ := ⨆ v : {v : E // v ≠ 0}, T.rayleighQuotient v
  have he : EigenAt A μ (fun i ↦ z i) := by
    funext i
    exact congrArg (fun w : E ↦ w i) hez.apply_eq_smul
  have hμ := (hr.2 μ _ hv he).trans hn
  have hb : BddAbove (Set.range (fun w : {v : E // v ≠ 0} ↦ T.rayleighQuotient w)) := by
    refine ⟨‖T‖,?_⟩
    rintro _ ⟨v,rfl⟩
    exact (le_abs_self _).trans (T.rayleighQuotient_le_norm v)
  by_cases hu : u = 0
  · simp [hu]
  let w : E := WithLp.toLp 2 u
  have hw : w ≠ 0 := fun e ↦ hu (congrArg WithLp.ofLp e)
  have hw' : T.rayleighQuotient w ≤ 0 := (le_ciSup hb ⟨w,hw⟩).trans hμ
  have hne : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) _
  have hq : T.reApplyInnerSelf w ≤ 0 := by
    simpa only [zero_mul] using (div_le_iff₀ hne).mp hw'
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, PiLp.inner_apply] at hq
  exact hq

theorem reduction (hA : GraphMatrix A) (hr : GreatestEigenvalue A r)
    (he : EigenAt A r x) :
    let B := A + (-r) • 1
    GraphMatrix B ∧ B.mulVec x = 0 ∧ ∀ u, dotProduct u (B.mulVec u) ≤ 0 := by
  have hb := graphMatrix_shift hA (-r)
  have hz := (greatestEigenvalue_shift_iff A r (-r)).mpr hr
  have hk := (eigen_shift_iff A r (-r) x).mpr he
  simp only [add_neg_cancel] at hz
  exact ⟨hb,by simpa [EigenAt] using hk,nonpos_of_greatest hb hz le_rfl⟩

end ANNS.GraphMatrices.KU
