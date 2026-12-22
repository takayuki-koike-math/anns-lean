module

public import ANNS.ChapterIII.PerezBesselBase

/-! # ANNS III.3.22. Finite Bessel bound for exterior modes

The derivative at infinity is normalized to one. The remaining Fourier
frequencies are -2, -3, … . Extend the sequence by zero on the missing
frequencies before applying Parseval.
-/

@[expose] public section
noncomputable section

open Set MeasureTheory Metric
open scoped Real

namespace ANNS.ChapterIII.Dynamics.Perez.Bessel

local notation "T" => (π - -π)

private def mode (n : ℕ) : ℤ := -((n : ℤ) + 2)

private theorem mode_inj : Function.Injective mode := by
  intro m n e
  unfold mode at e
  omega

private theorem mode_ne (n : ℕ) : mode n ≠ 0 := by unfold mode; omega

private theorem mode_exp (x : ℝ) (n : ℕ) :
    fourier (mode n) (x : AddCircle T) = ((Circle.exp x : ℂ)⁻¹) ^ (n + 2) := by
  rw [fourier_coe_apply, Circle.coe_exp, ← Complex.exp_neg, ← Complex.exp_natCast_mul]
  apply congrArg Complex.exp
  rw [mode]
  push_cast
  have hπ : (π : ℂ) - -π ≠ 0 := by exact_mod_cast (by linarith [Real.pi_pos] : T ≠ 0)
  rw [div_eq_iff hπ]
  ring

/-- The squared norm integral bounds the energy in any finite initial segment. -/
theorem lower {c : ℕ → ℂ} {f : ℝ → ℂ} (N : ℕ)
    (hf : ∀ x, HasSum (fun n : ℕ => c n * ((Circle.exp x : ℂ)⁻¹) ^ (n + 2)) (f x - 1)) :
    (2 * π) * (1 + ∑ n ∈ Finset.range N, ‖c n‖ ^ 2) ≤
      ∫ x in Ioo (-π) π, ‖f x‖ ^ 2 := by
  have hs : Summable c := by simpa using (hf 0).summable
  let a : ℤ → ℂ := Function.extend mode c 0
  have ha : Summable a := (summable_extend_zero mode_inj).mpr hs
  have out (m : ℤ) (hm : m ∉ Set.range mode) : a m = 0 :=
    Function.extend_apply' (f := mode) c (0 : ℤ → ℂ) m hm
  have hin (n : ℕ) : a (mode n) = c n := mode_inj.extend_apply _ _ _
  let b : ℤ → ℂ := fun m => (if m = 0 then 1 else 0) + a m
  have hb : Summable b := (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).summable.add ha
  have hF (x : ℝ) : HasSum (fun m : ℤ => fourier m (x : AddCircle T) * b m) (f x) := by
    have hv : HasSum (fun m : ℤ => fourier m (x : AddCircle T) * a m) (f x - 1) := by
      apply (mode_inj.hasSum_iff (fun m hm => by rw [out m hm, mul_zero])).mp
      exact (hf x).congr_fun (fun n => by
        simp only [Function.comp_apply,hin,mode_exp]; rw [mul_comm])
    have hu := (hasSum_ite_eq (0 : ℤ) (1 : ℂ)).add hv
    rw [show 1 + (f x - 1) = f x by ring] at hu
    refine hu.congr_fun (fun m => ?_)
    by_cases hm : m = 0
    · subst m
      simp [b]
    · simp [b,hm]
  have hp := parseval hb hF
  let s := (Finset.range N).image mode
  have hz : 0 ∉ s := by
    simp only [s,Finset.mem_image,not_exists,not_and]
    exact fun n _ => mode_ne n
  have hb0 : b 0 = 1 := by
    have he : (0 : ℤ) ∉ Set.range mode := by rintro ⟨n,h⟩; exact mode_ne n h
    simp [b,out 0 he]
  have hm (n : ℕ) : b (mode n) = c n := by simp [b,mode_ne n,hin]
  have h := hp.summable.sum_le_tsum (insert 0 s) (fun i _ => sq_nonneg _)
  rw [hp.tsum_eq,Finset.sum_insert hz,hb0,norm_one,one_pow] at h
  dsimp only [s] at h
  rw [Finset.sum_image mode_inj.injOn] at h
  simp only [hm] at h
  rw [← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * π),mul_comm] at h
  exact h

end ANNS.ChapterIII.Dynamics.Perez.Bessel
