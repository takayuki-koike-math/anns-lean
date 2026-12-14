module

public import ANNS.ChapterI.RellichCriterion

/-! # Translation estimates for each ordered Sobolev coordinate

The canonical sorted word for α + eᵢ represents differentiation once
more in direction i, by interchange of smooth mixed partials.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.CompactSobolev
open SmoothFields SmoothPartials

variable {n m : ℕ}

def raiseIndex (α : MultiIndex n m) (i : Fin n) : MultiIndex n (m+1) :=
  wordIndex (Fin.cons i (canonicalDirections α))

theorem raiseIndex_perm (α : MultiIndex n m) (i : Fin n) :
    (canonicalWord (raiseIndex α i)).Perm (i :: canonicalWord α) := by
  simpa [raiseIndex,List.ofFn_succ,ofFn_canonicalDirections] using
    canonicalWord_perm (Fin.cons i (canonicalDirections α))

theorem raiseIndex_apply (α : MultiIndex n m) (i j : Fin n) :
    (raiseIndex α i).val j = α.val j + if i = j then 1 else 0 := by
  rw [← canonicalWord_count,(raiseIndex_perm α i).count_eq,List.count_cons,canonicalWord_count]
  simp

theorem partial_raised {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : Fin n → E) (α : MultiIndex n m) (i : Fin n) (f : compactSubmodule E) (x : E) :
    partialLM b (raiseIndex α i) f x = fderiv ℝ (partialLM b α f) x (b i) :=
  word_perm isOpen_univ (smooth E ℂ f.val).contDiffOn ((raiseIndex_perm α i).map b) (mem_univ x)

theorem sum_ae {I E : Type*} [MeasurableSpace E] (μ : Measure E)
    (s : Finset I) (u : I → Lp ℂ 2 μ) (f : I → E → ℂ)
    (h : ∀ i, u i =ᵐ[μ] f i) :
    (∑ i ∈ s,u i : Lp ℂ 2 μ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (u i) (∑ j ∈ s,u j),h i,ih] with x hx hy hz
    rw [hx,Pi.add_apply,hy,hz]

variable (μ : Measure (Fin n → ℝ)) [μ.IsAddHaarMeasure]

theorem partial_direction_ae (α : MultiIndex n m) (f : compactSubmodule (Fin n → ℝ)) (v : (Fin n → ℝ)) :
    (∑ i, v i • partialL2 (Pi.basisFun ℝ (Fin n)) μ (raiseIndex α i) f : Lp ℂ 2 μ) =ᵐ[μ]
      fun x ↦ fderiv ℝ (partialLM (Pi.basisFun ℝ (Fin n)) α f) x v := by
  refine (sum_ae μ _ _ (fun i x ↦ v i • partialLM (Pi.basisFun ℝ (Fin n)) (raiseIndex α i) f x) ?_).trans ?_
  · intro i
    filter_upwards [Lp.coeFn_smul (v i) (partialL2 (Pi.basisFun ℝ (Fin n)) μ (raiseIndex α i) f),
      partialL2_ae (Pi.basisFun ℝ (Fin n)) μ (raiseIndex α i) f] with x hx hy
    rw [hx,Pi.smul_apply,hy]
    rfl
  · filter_upwards [] with x
    have hv : ∑ i, v i • (Pi.basisFun ℝ (Fin n)) i = v := by
      simpa only [Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin n)).sum_repr v
    simp_rw [partial_raised,← map_smul,← map_sum,hv]

theorem partial_translation (α : MultiIndex n m) (f : compactSubmodule (Fin n → ℝ))
    {B : ℝ} (hb : ∀ i, ‖partialL2 (Pi.basisFun ℝ (Fin n)) μ (raiseIndex α i) f‖ ≤ B) (v : (Fin n → ℝ)) :
    ‖L2Translations.shift μ v (partialL2 (Pi.basisFun ℝ (Fin n)) μ α f) - partialL2 (Pi.basisFun ℝ (Fin n)) μ α f‖ ≤
      n * B * ‖v‖ := by
  apply le_trans (shift_estimate μ _ _ (partialL2_ae (Pi.basisFun ℝ (Fin n)) μ α f)
    ((partial_smooth (Pi.basisFun ℝ (Fin n)) α f).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) v (partial_direction_ae μ α f (-v)))
  calc
    _ ≤ ∑ _i : Fin n, ‖v‖ * B := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul (by simpa using norm_le_pi_norm (-v) i) (hb i)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

end ANNS.CompactSobolev
