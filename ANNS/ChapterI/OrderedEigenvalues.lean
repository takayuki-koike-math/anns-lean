module

public import ANNS.ChapterI.RootContinuity
public import ANNS.ChapterI.HermitianMatrices
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

/-! # Ordered Hermitian eigenvalues: Chapter-end Exercise I.2

The Appendix (pp. 864–865) first reduces to continuity of the ordered eigenvalues
of a Hermitian matrix. We reuse the proper coefficient map from I.1.3: its
restriction to decreasing real root tuples is injective and remains proper,
hence is a closed embedding. This handles repeated eigenvalues without choosing
continuous eigenvectors or an arbitrary ordering of complex roots.
-/

@[expose] public section

open Set Topology Polynomial
open scoped ComplexOrder

namespace ANNS.OrderedEigenvalues

open RootContinuity

/-- Decreasing tuples of real roots, represented inside the complex root space. -/
abbrev OrderedRealRoots (n : ℕ) :=
  {z : Fin n → ℂ // (∀ i, (z i).im = 0) ∧ Antitone (fun i => (z i).re)}

theorem orderedRealRoots_isClosed (n : ℕ) :
    IsClosed {z : Fin n → ℂ | (∀ i, (z i).im = 0) ∧ Antitone (fun i => (z i).re)} := by
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (Complex.continuous_im.comp (continuous_apply i)) continuous_const
  · exact isClosed_antitone.preimage
      (continuous_pi fun i => Complex.continuous_re.comp (continuous_apply i))

theorem ordered_coefficients_injective {n : ℕ} :
    Function.Injective (fun z : OrderedRealRoots n => coefficients z.val) := by
  intro z w h
  have hp := ((coefficients_eq_iff_perm z.val w.val).mp h).map Complex.re
  simp only [List.map_ofFn] at hp
  have hre := List.ofFn_inj.mp
    (hp.eq_of_sortedGE z.property.2.sortedGE_ofFn w.property.2.sortedGE_ofFn)
  apply Subtype.ext
  funext i
  apply Complex.ext
  · exact congrFun hre i
  · rw [z.property.1 i, w.property.1 i]

/-- Sorted real roots are continuously recoverable from their coefficients. -/
theorem ordered_coefficients_isClosedEmbedding (n : ℕ) :
    IsClosedEmbedding (fun z : OrderedRealRoots n => coefficients z.val) := by
  have he : IsClosedEmbedding (Subtype.val : OrderedRealRoots n → Fin n → ℂ) :=
    (orderedRealRoots_isClosed n).isClosedEmbedding_subtypeVal
  exact IsClosedEmbedding.of_continuous_injective_isClosedMap
    (coefficients_continuous.comp he.continuous) ordered_coefficients_injective
    (coefficients_proper.comp he.isProperMap).isClosedMap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Characteristic coefficients vary continuously in the matrix entries. -/
theorem continuous_charpoly_coeff (i : Fin (Fintype.card ι)) :
    Continuous (fun M : Matrix ι ι ℂ => M.charpoly.coeff i) := by
  classical
  have heq (M : Matrix ι ι ℂ) : M.charpoly.coeff i =
      (-1 : ℂ) ^ (Fintype.card ι - i.val) *
        ∑ s ∈ Finset.univ.powersetCard (Fintype.card ι - i.val),
          (M.submatrix (Subtype.val : s → ι) (Subtype.val : s → ι)).det := by
    simpa only [Nat.sub_sub_self i.isLt.le] using
      Matrix.charpoly_coeff_eq_sum_minors M (Fintype.card ι - i.val) (Nat.sub_le _ _)
  simp_rw [heq]
  fun_prop

noncomputable def eigenvalueTuple {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    OrderedRealRoots (Fintype.card ι) :=
  ⟨fun i => (hM.eigenvalues₀ i : ℂ), fun _ => rfl, by simpa using hM.eigenvalues₀_antitone⟩

theorem eigenvalueTuple_rootPolynomial {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    rootPolynomial (eigenvalueTuple hM).val = M.charpoly := by
  have hr : M.charpoly.roots = rootMultiset (eigenvalueTuple hM).val := by
    simpa [rootMultiset, eigenvalueTuple, Fin.univ_val_map, Function.comp_def] using
      hM.roots_charpoly_eq_eigenvalues₀
  rw [rootPolynomial_eq_multiset_prod, ← hr]
  exact ((IsAlgClosed.splits M.charpoly).eq_prod_roots_of_monic M.charpoly_monic).symm

/-- Continuity of all ordered eigenvalues, including at multiplicities. -/
theorem continuous_eigenvalues₀ {T : Type*} [TopologicalSpace T]
    (M : T → Matrix ι ι ℂ) (hM : Continuous M) (hHerm : ∀ t, (M t).IsHermitian)
    (i : Fin (Fintype.card ι)) : Continuous (fun t => (hHerm t).eigenvalues₀ i) := by
  have ht : Continuous (fun t => eigenvalueTuple (hHerm t)) := by
    apply (ordered_coefficients_isClosedEmbedding (Fintype.card ι)).isEmbedding.continuous_iff.mpr
    apply continuous_pi
    intro j
    simpa only [Function.comp_def, coefficients, eigenvalueTuple_rootPolynomial] using
      (continuous_charpoly_coeff j).comp hM
  exact Complex.continuous_re.comp ((continuous_apply i).comp (continuous_subtypeVal.comp ht))

open scoped MatrixOrder Matrix.Norms.L2Operator

/-- The positive square root varies continuously on positive definite matrices. -/
theorem continuous_positive_sqrt {T : Type*} [TopologicalSpace T]
    (W : T → Matrix ι ι ℂ) (hW : Continuous W) (hpos : ∀ t, (W t).PosDef) :
    Continuous (fun t => CFC.sqrt (W t)) :=
  CFC.continuousOn_sqrt.comp_continuous hW (fun t => (hpos t).posSemidef.nonneg)

/-- Continuity of the inverse positive square root in the Appendix reduction. -/
theorem continuous_inverse_sqrt {T : Type*} [TopologicalSpace T]
    (W : T → Matrix ι ι ℂ) (hW : Continuous W) (hpos : ∀ t, (W t).PosDef) :
    Continuous (fun t => (CFC.sqrt (W t))⁻¹) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hu := (ChapterI.positive_sqrt_posDef (hpos t)).isUnit
  have hi : ContinuousAt (fun A : Matrix ι ι ℂ => A⁻¹) (CFC.sqrt (W t)) := by
    have heq : (fun A : Matrix ι ι ℂ => A⁻¹) = Ring.inverse :=
      funext Matrix.nonsing_inv_eq_ringInverse
    rw [heq]
    simpa only [hu.unit_spec] using
      NormedRing.inverse_continuousAt hu.unit
  have hs : ContinuousAt (fun u : T => CFC.sqrt (W u)) t :=
    (continuous_positive_sqrt W hW hpos).continuousAt
  exact ContinuousAt.comp (f := fun u : T => CFC.sqrt (W u)) (x := t) hi hs

/-- The Hermitian matrix defining the eigenvalues of `H` relative to `W` in ANNS. -/
noncomputable def relativeMatrix (H W : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (CFC.sqrt W)⁻¹ * H * (CFC.sqrt W)⁻¹

theorem relativeMatrix_isHermitian {H W : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hW : W.PosDef) : (relativeMatrix H W).IsHermitian := by
  have hs := (ChapterI.positive_sqrt_posDef hW).isHermitian.inv
  simpa only [relativeMatrix, hs.eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt W)⁻¹ hH

theorem continuous_relativeMatrix {T : Type*} [TopologicalSpace T]
    (H W : T → Matrix ι ι ℂ) (hH : Continuous H) (hW : Continuous W)
    (hpos : ∀ t, (W t).PosDef) : Continuous (fun t => relativeMatrix (H t) (W t)) :=
  ((continuous_inverse_sqrt W hW hpos).mul hH).mul (continuous_inverse_sqrt W hW hpos)

/-- Ordered generalized eigenvalues, counted with algebraic multiplicity. -/
noncomputable def relativeEigenvalues {H W : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hW : W.PosDef) : Fin (Fintype.card ι) → ℝ :=
  (relativeMatrix_isHermitian hH hW).eigenvalues₀

theorem relativeEigenvalues_antitone {H W : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hW : W.PosDef) : Antitone (relativeEigenvalues hH hW) :=
  (relativeMatrix_isHermitian hH hW).eigenvalues₀_antitone

theorem relativeEigenvalues_roots {H W : Matrix ι ι ℂ}
    (hH : H.IsHermitian) (hW : W.PosDef) :
    (relativeMatrix H W).charpoly.roots =
      (List.ofFn (fun i => (relativeEigenvalues hH hW i : ℂ)) : Multiset ℂ) := by
  simpa [relativeEigenvalues, Fin.univ_val_map, Function.comp_def] using
    (relativeMatrix_isHermitian hH hW).roots_charpoly_eq_eigenvalues₀

end ANNS.OrderedEigenvalues

namespace ANNS.ChapterI

/-- ANNS chapter-end Exercise I.2, including arbitrary continuous positive definite weights.
The parameter space may be any topological space. For the text take the subtype of its open `U`. -/
theorem exercise_2 {T ι : Type*} [TopologicalSpace T] [Fintype ι] [DecidableEq ι]
    (H W : T → Matrix ι ι ℂ) (hH : Continuous H) (hW : Continuous W)
    (hHerm : ∀ t, (H t).IsHermitian) (hpos : ∀ t, (W t).PosDef)
    (i : Fin (Fintype.card ι)) :
    Continuous (fun t => OrderedEigenvalues.relativeEigenvalues (hHerm t) (hpos t) i) :=
  OrderedEigenvalues.continuous_eigenvalues₀ _
    (OrderedEigenvalues.continuous_relativeMatrix H W hH hW hpos)
    (fun t => OrderedEigenvalues.relativeMatrix_isHermitian (hHerm t) (hpos t)) i

end ANNS.ChapterI
