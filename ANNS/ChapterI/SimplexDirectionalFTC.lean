module

public import ANNS.ChapterI.SimplexSliceIntegral
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! # The fundamental theorem on all coordinate slices of a simplex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexCurrents

theorem insertNth_hasDerivAt (n : ℕ) (i : Fin (n+1)) (y : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ i.insertNth (α := fun _ ↦ ℝ) s y) (Pi.single i 1) t := by
  apply hasDerivAt_pi.mpr
  intro j
  induction j using i.succAboveCases with
  | x =>
    simp only [Fin.insertNth_apply_same, Pi.single_eq_same]
    exact (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasDerivAt
  | p j => simpa using hasDerivAt_const t (y j)

theorem integral_coordinate_fderiv (n : ℕ) (i : Fin (n+1)) (F : (Fin (n+1) → ℝ) → ℂ)
    {U : Set (Fin (n+1) → ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U)
    (hΔ : simplex (n+1) ⊆ U) :
    (∫ x in simplex (n+1),fderiv ℝ F x (Pi.single i 1))=
      ∫ y in simplex n,F (i.insertNth (height n y) y)-F (i.insertNth 0 y) := by
  have hc : ContinuousOn (fun x ↦ fderiv ℝ F x (Pi.single i 1)) U :=
    (hF.continuousOn_fderiv_of_isOpen hU (by simp)).clm_apply continuousOn_const
  rw [integral_slice n i _ ((hc.mono hΔ).integrableOn_compact (simplex_isCompact (n+1)))]
  apply setIntegral_congr_fun (simplex_isCompact n).measurableSet
  intro y hy
  have hmem {t : ℝ} (ht : t ∈ Icc 0 (height n y)) : i.insertNth t y ∈ U :=
    hΔ ((mem_simplex_insertNth n i t y).mpr ⟨hy,ht⟩)
  have hd (t : ℝ) (ht : t ∈ Icc 0 (height n y)) :
      HasDerivAt (fun s : ℝ ↦ F (i.insertNth s y))
        (fderiv ℝ F (i.insertNth t y) (Pi.single i 1)) t :=
    ((hF.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hmem ht))).hasFDerivAt.comp_hasDerivAt t
      (insertNth_hasDerivAt n i y t)
  have hcont : ContinuousOn (fun t : ℝ ↦ fderiv ℝ F (i.insertNth t y) (Pi.single i 1))
      (Icc 0 (height n y)) :=
    hc.comp (fun t _ ↦ (insertNth_hasDerivAt n i y t).continuousAt.continuousWithinAt)
      (fun t ht ↦ hmem ht)
  dsimp only
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (height_nonneg n hy)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd t (by simpa only [uIcc_of_le (height_nonneg n hy)] using ht))
    (hcont.intervalIntegrable_of_Icc (height_nonneg n hy))

end ANNS.SimplexCurrents
