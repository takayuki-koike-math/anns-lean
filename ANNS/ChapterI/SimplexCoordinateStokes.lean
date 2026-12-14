module

public import ANNS.ChapterI.SimplexDirectionalFTC
public import ANNS.ChapterI.BoxFormStokes

/-! # All-dimensional simplex Stokes in coordinate flux form

This theorem has actual differential forms and the actual standard simplex.
The boundary is expressed by the two endpoints of every coordinate slice.
Identification with the single oriented slanted-face current is a separate
geometric step; no oriented-boundary identity is assumed here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexFormStokes
open SimplexCurrents BoxFormStokes

def coordinateBoundary (n : ℕ) (η : Model n → Form n) : ℂ :=
  ∑ i : Fin (n+1),∫ y in simplex n,
    faceCoefficient n i (η (i.insertNth (height n y) y))-
      faceCoefficient n i (η (i.insertNth 0 y))

theorem stokes_coordinate (n : ℕ) (η : Model n → Form n)
    {U : Set (Model n)} (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U)
    (hΔ : simplex (n+1) ⊆ U) :
    (∫ x in simplex (n+1),extDeriv η x (frame n))=coordinateBoundary n η := by
  have hd (x : Model n) (hx : x ∈ U) : DifferentiableAt ℝ η x :=
    (hη.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  have hfd := hη.continuousOn_fderiv_of_isOpen hU (by simp)
  have hi (i : Fin (n+1)) :
      IntegrableOn (fun x ↦ faceCoefficient n i (fderiv ℝ η x (frame n i)))
        (simplex (n+1)) :=
    (((faceCoefficient n i).continuous.comp_continuousOn
      (hfd.clm_apply continuousOn_const)).mono hΔ).integrableOn_compact
        (simplex_isCompact (n+1))
  simp_rw [extDeriv_coefficient]
  rw [integral_finsetSum _ (fun i _ ↦ hi i)]
  apply Finset.sum_congr rfl
  intro i _
  have he (x : Model n) (hx : x ∈ simplex (n+1)) :
      faceCoefficient n i (fderiv ℝ η x (frame n i))=
        fderiv ℝ (fun y ↦ faceCoefficient n i (η y)) x (Pi.single i 1) := by
    exact (congrArg (fun L : Model n →L[ℝ] ℂ ↦ L (Pi.single i 1))
      (((faceCoefficient n i).restrictScalars ℝ).hasFDerivAt.comp x
        (hd x (hΔ hx)).hasFDerivAt).fderiv).symm
  rw [setIntegral_congr_fun (simplex_isCompact (n+1)).measurableSet he]
  exact integral_coordinate_fderiv n i _ hU
    (((faceCoefficient n i).restrictScalars ℝ).contDiff.comp_contDiffOn hη) hΔ

theorem stokes_coordinate_global (n : ℕ) (η : Model n → Form n)
    (hη : ContDiff ℝ ∞ η) :
    (∫ x in simplex (n+1),extDeriv η x (frame n))=coordinateBoundary n η :=
  stokes_coordinate n η isOpen_univ hη.contDiffOn (subset_univ _)

end ANNS.SimplexFormStokes
