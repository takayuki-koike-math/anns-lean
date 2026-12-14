module

public import ANNS.ChapterI.DifferentialOperatorSupport
public import ANNS.ChapterI.SobolevOverlapCoordinates

/-! # The actual partition decomposition of a differential operator

The input is reconstructed by the squares of the partition. Locality
places each localized output in the compact intersection of two chart
carriers, which is the region where the L2 coordinate estimate applies.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

def squarePiece (j : P.Index) : C.compatible →L[ℂ] C.compatible :=
  C.smoothMultiply (fun x ↦ (P.weight j x : ℂ)^2) (by
    have he : (fun x ↦ (P.weight j x : ℂ)^2)=Complex.ofRealCLM ∘ (fun x ↦ (P.weight j x)^2) := by
      funext x
      exact (Complex.ofReal_pow _ _).symm
    rw [he]
    exact Complex.ofRealCLM.contMDiff.comp ((P.weight j).property.pow 2))

theorem squarePiece_glue (j : P.Index) (f : C.compatible) (x : M) :
    C.glue (C.squarePiece P j f) x=(P.weight j x : ℂ)^2 • C.glue f x := C.smoothMultiply_glue _ _ f x

theorem squarePiece_supported (j : P.Index) (f : C.compatible) :
    C.squarePiece P j f ∈ C.supported (tsupport (P.weight j)) := by
  intro x hx
  change C.glue (C.squarePiece P j f) x=0
  rw [C.squarePiece_glue P j f x,image_eq_zero_of_notMem_tsupport hx]
  simp

theorem squarePiece_sum (f : C.compatible) : ∑ j : P.Index,C.squarePiece P j f=f := by
  apply C.glue_injective
  funext x
  change C.globalEvaluation x (∑ j : P.Index,C.squarePiece P j f)=C.glue f x
  rw [map_sum]
  change (∑ j : P.Index,C.glue (C.squarePiece P j f) x)=_
  simp only [C.squarePiece_glue,← Finset.sum_smul]
  have h : ∑ j : P.Index,(P.weight j x : ℂ)^2=1 := by exact_mod_cast P.sum_sq x
  rw [h,one_smul]

variable {m : ℕ} (Q : C.DifferentialOperator m)

def differentialPiece (f : C.compatible) (i j : P.Index) (a : Fin r) :
    SmoothFields.compactSubmodule (Fin n → ℝ) :=
  C.sobolevCoordinateLM P i a (Q.map (C.squarePiece P j f))

theorem differentialPiece_sum (f : C.compatible) (i : P.Index) (a : Fin r) :
    (∑ j : P.Index,C.differentialPiece P Q f i j a)=C.sobolevCoordinateLM P i a (Q.map f) := by
  unfold differentialPiece
  rw [← map_sum,← map_sum,C.squarePiece_sum]

variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem differentialPiece_tsupport (f : C.compatible) (i j : P.Index) (a : Fin r) :
    tsupport (C.differentialPiece P Q f i j a).val.val ⊆ C.overlapCarrier C P P i j := by
  apply LocalCalculus.indicator_tsupport_subset (C.overlapCarrier_compact C P P i j).isClosed
  intro y hy hn
  by_cases hj : (C.chart (P.chart i)).symm y ∈ tsupport (P.weight j)
  · have hi : (C.chart (P.chart i)).symm y ∉ tsupport (P.weight i) :=
      fun h ↦ hn ⟨_,⟨h,hj⟩,(C.chart (P.chart i)).right_inv hy⟩
    simp only [sobolevRaw,image_eq_zero_of_notMem_tsupport hi,Complex.ofReal_zero,zero_mul]
  · have hs := C.differentialOperator_supported Q (isClosed_tsupport (P.weight j)) _
      (C.squarePiece_supported P j f)
    have hz := C.coordinateValue_zero_of_supported _ hs (P.chart i) hy hj
    change (P.weight i ((C.chart (P.chart i)).symm y) : ℂ)*
      C.coordinateValue (Q.map (C.squarePiece P j f)) (P.chart i) y a=0
    rw [hz]
    simp

def pieceTransitionMatrix (i j : P.Index) (a b : Fin r) (y : Fin n → ℝ) : ℂ :=
  (P.weight j ((C.chart (P.chart i)).symm y) : ℂ)*C.mixedMatrix C (P.chart i) (P.chart j) y a b

theorem pieceTransitionMatrix_smooth (i j : P.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (C.pieceTransitionMatrix P i j a b)
      (C.mixedTransition C (P.chart i) (P.chart j)).source := by
  have hw : ContDiffOn ℝ ∞ (fun y ↦ (P.weight j ((C.chart (P.chart i)).symm y) : ℂ))
      (C.mixedTransition C (P.chart i) (P.chart j)).source :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
      ((P.weight j).property.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth (P.chart i))).mono inter_subset_left)))
  exact hw.mul (C.mixedMatrix_smooth C (P.chart i) (P.chart j) a b)

omit [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)] in
theorem squarePiece_coordinate (f : C.compatible) (i j : P.Index) (a : Fin r) :
    EqOn (fun y ↦ C.coordinateValue (C.squarePiece P j f) (P.chart i) y a)
      (fun y ↦ ∑ b : Fin r,C.pieceTransitionMatrix P i j a b y*
        C.sobolevCoordinate P f j b (C.mixedTransition C (P.chart i) (P.chart j) y))
      (C.mixedTransition C (P.chart i) (P.chart j)).source := by
  intro y hy
  let e := C.mixedTransition C (P.chart i) (P.chart j)
  have hs (b : Fin r) : C.sobolevCoordinate P f j b (e y)=
      (P.weight j ((C.chart (P.chart i)).symm y) : ℂ)*(f.val (P.chart j) b).val (e y) := by
    rw [sobolevCoordinate,indicator_of_mem (e.mapsTo hy).1,sobolevRaw,C.mixedTransition_inverse C _ _ hy]
  change (P.weight j ((C.chart (P.chart i)).symm y) : ℂ)^2*(f.val (P.chart i) a).val y=_
  rw [C.coordinateFamily_mixed f (P.chart i) (P.chart j) hy a,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hs]
  unfold pieceTransitionMatrix
  ring

end ANNS.SmoothBundle.CoordinateCover
