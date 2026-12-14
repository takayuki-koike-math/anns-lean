module

public import ANNS.ChapterI.SimplexFaceGeometry
public import ANNS.ChapterI.SimplexCoordinateStokes

/-! # Stokes on the standard simplex with its single oriented slanted face

The coordinate fluxes are identified with the actual face parametrizations,
using proved volume-preserving changes of parameters and affine cofactor signs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ContDiff

namespace ANNS.SimplexFormStokes
open SimplexCurrents BoxFormStokes

def orientedBoundaryIntegral (n : ℕ) (η : Model n → Form n) : ℂ :=
  (∫ y in simplex n,η (slantedFace n y) (fun j ↦ slantedLinear n (Pi.single j 1)))-
    ∑ i : Fin (n+1),∫ y in simplex n,faceCoefficient n i (η (i.insertNth 0 y))

theorem coordinateBoundary_eq_oriented (n : ℕ) (η : Model n → Form n)
    {U : Set (Model n)} (hη : ContinuousOn η U) (hΔ : simplex (n+1) ⊆ U) :
    coordinateBoundary n η=orientedBoundaryIntegral n η := by
  have hu (i : Fin (n+1)) :
      ContinuousOn (fun y ↦ η (upperFace n i y)) (simplex n) :=
    hη.comp (continuous_upperFace n i).continuousOn (fun _ hy ↦ hΔ (upperFace_mem n i hy))
  have hl (i : Fin (n+1)) :
      ContinuousOn (fun y ↦ η (i.insertNth (α := fun _ ↦ ℝ) 0 y)) (simplex n) :=
    hη.comp (faceMap_smooth n i 0).continuous.continuousOn (fun _ hy ↦ hΔ (lowerFace_mem n i hy))
  have ht : ContinuousOn (fun y ↦ η (slantedFace n y)) (simplex n) := by
    simpa only [upperFace_zero] using hu 0
  have hiu (i : Fin (n+1)) :=
    ((faceCoefficient n i).continuous.comp_continuousOn (hu i)).integrableOn_compact (μ := volume) (simplex_isCompact n)
  have hil (i : Fin (n+1)) :=
    ((faceCoefficient n i).continuous.comp_continuousOn (hl i)).integrableOn_compact (μ := volume) (simplex_isCompact n)
  have hit (i : Fin (n+1)) :=
    ((faceCoefficient n i).continuous.comp_continuousOn ht).integrableOn_compact (μ := volume) (simplex_isCompact n)
  change (∑ i : Fin (n+1),∫ y in simplex n,
    faceCoefficient n i (η (upperFace n i y))-faceCoefficient n i (η (i.insertNth 0 y)))=_
  have hsplit (i : Fin (n+1)) :
      (∫ y in simplex n,faceCoefficient n i (η (upperFace n i y))-
        faceCoefficient n i (η (i.insertNth 0 y)))=
      (∫ y in simplex n,faceCoefficient n i (η (upperFace n i y)))-
        ∫ y in simplex n,faceCoefficient n i (η (i.insertNth 0 y)) :=
    integral_sub (hiu i) (hil i)
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib]
  unfold orientedBoundaryIntegral
  congr 1
  calc
    _=∑ i : Fin (n+1),∫ y in simplex n,faceCoefficient n i (η (slantedFace n y)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact integral_upperFace n i (fun x ↦ faceCoefficient n i (η x))
    _=∫ y in simplex n,∑ i : Fin (n+1),faceCoefficient n i (η (slantedFace n y)) :=
      (integral_finsetSum _ (fun i _ ↦ hit i)).symm
    _=_ := by
      apply setIntegral_congr_fun (simplex_isCompact n).measurableSet
      intro y _
      exact (slanted_cofactor n (η (slantedFace n y))).symm

theorem stokes_oriented (n : ℕ) (η : Model n → Form n)
    {U : Set (Model n)} (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U)
    (hΔ : simplex (n+1) ⊆ U) :
    (∫ x in simplex (n+1),extDeriv η x (frame n))=orientedBoundaryIntegral n η := by
  rw [stokes_coordinate n η hU hη hΔ,coordinateBoundary_eq_oriented n η hη.continuousOn hΔ]

theorem stokes_oriented_global (n : ℕ) (η : Model n → Form n) (hη : ContDiff ℝ ∞ η) :
    (∫ x in simplex (n+1),extDeriv η x (frame n))=orientedBoundaryIntegral n η :=
  stokes_oriented n η isOpen_univ hη.contDiffOn (subset_univ _)

end ANNS.SimplexFormStokes
