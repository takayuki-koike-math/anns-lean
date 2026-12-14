module

public import ANNS.ChapterI.EllipticGramParent
public import ANNS.ChapterI.LocalL2SobolevNorm

/-! # The partition W⁰ inner product uses identity blocks in its own frames
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {K U : Set (Chart n)} {G : P.Index → Chart n → Block r}

open scoped ComplexConjugate

theorem native_gram_formula :
    C.GramFormula P (ContinuousLinearEquiv.refl ℂ _) (fun _ _ ↦ diagonalBlock r 1) := by
  refine ⟨fun _ _ _ ↦ contDiffOn_const,fun _ _ _ ↦ positive_identity r,?_⟩
  intro s f
  simp only [ContinuousLinearEquiv.refl_apply,sobolev_inner_integral,localEnergy,
    gramPair_one,localVector]
  have hi (i : P.Index) (a : Fin r) :
      Integrable (fun y ↦ conj (C.sobolevCoordinate P s i a y) *
        C.sobolevCoordinate P f i a y) volume :=
    ((Complex.conjCLE.continuous.comp (C.sobolevCoordinate_smooth P s i a).continuous).mul
      (C.sobolevCoordinate_smooth P f i a).continuous).integrable_of_hasCompactSupport
        (C.sobolevCoordinate_compact P f i a).mul_left
  simp_rw [integral_finsetSum _ (fun a _ ↦ hi _ a)]
  rw [← Fintype.sum_prod_type (fun z : P.Index × Fin r ↦ ∫ y,
    conj (C.sobolevCoordinate P s z.1 z.2 y) * C.sobolevCoordinate P f z.1 z.2 y)]
  symm
  apply Fintype.sum_equiv (C.sobolevZeroIndexEquiv P).symm
  intro z
  have hp (g : C.compatible) : coordinatePartial (Pi.basisFun ℝ (Fin n)) (zeroIndex n)
      (C.sobolevCoordinate P g z.1 z.2) = C.sobolevCoordinate P g z.1 z.2 :=
    partial_zero (Pi.basisFun ℝ (Fin n)) (C.sobolevCoordinateLM P z.1 z.2 g)
  change _ = ∫ y,inner ℂ (coordinatePartial (Pi.basisFun ℝ (Fin n)) (zeroIndex n)
    (C.sobolevCoordinate P s z.1 z.2) y) (coordinatePartial (Pi.basisFun ℝ (Fin n)) (zeroIndex n)
    (C.sobolevCoordinate P f z.1 z.2) y)
  simp only [hp,RCLike.inner_apply,mul_comm]

end ANNS.SmoothBundle.CoordinateCover
