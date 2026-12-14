module

public import ANNS.ChapterI.DifferentialSobolevPieces
public import ANNS.ChapterI.CompactDifferentialL2Bounds

/-! # The localized global operator has the proved differential-pullback formula

Both coefficient families are constructed from the actual operator, square
partition and bundle transition. The formula is derived, not supplied as
an estimate or compatibility assumption.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Filter Topology Bundle
open scoped ContDiff Manifold Classical

namespace ANNS.SmoothBundle.CoordinateCover
open SmoothPartials

abbrev DifferentialTerm (n r m : ℕ) := CoordinatePDE.JetIndex n m × Fin r

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

def differentialOuter (i : P.Index) (a : Fin r) (z : DifferentialTerm n r m) (y : Fin n → ℝ) : ℂ :=
  (P.weight i ((C.chart (P.chart i)).symm y) : ℂ)*Q.coefficients (P.chart i) z.1 y a z.2

theorem differentialOuter_smooth (i j : P.Index) (a : Fin r) (z : DifferentialTerm n r m) :
    ContDiffOn ℝ ∞ (C.differentialOuter P Q i a z)
      (C.mixedTransition C (P.chart i) (P.chart j)).source := by
  have hw : ContDiffOn ℝ ∞ (fun y ↦ (P.weight i ((C.chart (P.chart i)).symm y) : ℂ))
      (C.mixedTransition C (P.chart i) (P.chart j)).source :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
      ((P.weight i).property.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas (C.chart_smooth (P.chart i))).mono inter_subset_left)))
  exact hw.mul ((Q.smooth (P.chart i) z.1 a z.2).mono inter_subset_left)

theorem differentialPiece_expression (f : C.compatible) (i j : P.Index) (a : Fin r) :
    EqOn (C.differentialPiece P Q f i j a).val.val
      (CompactDifferentialBounds.expression (Pi.basisFun ℝ (Fin n))
        (C.mixedTransition C (P.chart i) (P.chart j))
        (fun z : DifferentialTerm n r m ↦ z.1.1.val) (fun z ↦ z.1.2)
        (C.differentialOuter P Q i a) (fun z b ↦ C.pieceTransitionMatrix P i j z.2 b)
        (fun b ↦ (C.sobolevCoordinateLM P j b f).val.val))
      (C.mixedTransition C (P.chart i) (P.chart j)).source := by
  intro y hy
  have hy0 : y ∈ (C.chart (P.chart i)).target := hy.1
  change C.sobolevCoordinate P (Q.map (C.squarePiece P j f)) i a y=_
  rw [sobolevCoordinate,indicator_of_mem hy0]
  change (P.weight i ((C.chart (P.chart i)).symm y) : ℂ)*
    C.coordinateValue (Q.map (C.squarePiece P j f)) (P.chart i) y a=_
  rw [Q.expression _ (P.chart i) y hy0]
  simp only [CoordinatePDE.applyOperator,Finset.mul_sum,CompactDifferentialBounds.expression,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro b _
  have hd := partial_congr_on (Pi.basisFun ℝ (Fin n)) z.2
    (C.mixedTransition C (P.chart i) (P.chart j)).open_source
      (C.squarePiece_coordinate P f i j b) hy
  rw [hd]
  change _=(P.weight i ((C.chart (P.chart i)).symm y) : ℂ)*
    Q.coefficients (P.chart i) z y a b*_
  rw [mul_assoc]
  congr 2

end ANNS.SmoothBundle.CoordinateCover
