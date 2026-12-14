module

public import ANNS.ChapterII.GraphSpectral

/-! # ANNS II.2.5: the remaining Perron--Frobenius conclusions -/

@[expose] public section

open Matrix Finset
open scoped BigOperators

namespace ANNS.GraphMatrices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A positive eigenvector spans its entire eigenspace. -/
theorem eigenspace_eq_span {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} {v : ι → ℝ} (hv : Positive v) (he : EigenAt A lam v) :
    Module.End.eigenspace (Matrix.toEuclideanLin A) lam =
      Submodule.span ℝ {WithLp.toLp 2 v} := by
  ext x
  rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hx' : EigenAt A lam (fun i => x i) := by
      funext i
      exact congrArg (fun w : EuclideanSpace ℝ ι => w i) hx
    obtain ⟨c,hc⟩ := eigen_eq_smul_positive hA hv he hx'
    refine ⟨c,?_⟩
    ext i
    exact (congr_fun hc i).symm
  · rintro ⟨c,rfl⟩
    rw [map_smul]
    have he' : Matrix.toEuclideanLin A (WithLp.toLp 2 v) =
        lam • WithLp.toLp 2 v := by
      ext i
      exact congr_fun he i
    rw [he', smul_smul, smul_smul, mul_comm]

/-- Geometric simplicity becomes algebraic simplicity for a real symmetric matrix. -/
theorem positive_eigenvalue_simple {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} {v : ι → ℝ} (hv : Positive v) (he : EigenAt A lam v) :
    A.charpoly.rootMultiplicity lam = 1 := by
  classical
  have hdim : Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin A) lam) = 1 := by
    rw [eigenspace_eq_span hA hv he]
    apply finrank_span_singleton
    intro h
    exact positive_ne_zero hv (congrArg WithLp.ofLp h)
  have hc : (Finset.univ.filter (fun i => hA.isHermitian.eigenvalues₀ i = lam)).card = 1 := by
    exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian).card_filter_eigenvalues_eq
      finrank_euclideanSpace lam).trans hdim
  rw [← Polynomial.count_roots, hA.isHermitian.roots_charpoly_eq_eigenvalues₀,
    Multiset.count_map]
  simpa [Function.comp_def, Finset.card, eq_comm] using hc

end ANNS.GraphMatrices

namespace ANNS.ChapterII

open ANNS.GraphMatrices
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

omit [Nonempty ι] in
/-- ANNS II.2.5(i), expressed for all complex roots of the characteristic polynomial. -/
theorem theorem_2_5_real_roots {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {z : ℂ} (hz : (A.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z) : z.im = 0 := by
  have hAc : (A.map (fun x : ℝ => (x : ℂ))).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.map_apply, hA.symmetric]
  have hmem := (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr hz
  rw [hAc.roots_charpoly_eq_eigenvalues] at hmem
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hmem
  rw [← hi]
  simp

/-- ANNS II.2.5(ii): the largest eigenvalue is an algebraically simple root. -/
theorem theorem_2_5_simple {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam) : A.charpoly.rootMultiplicity lam = 1 := by
  obtain ⟨μ,v,hv,he,hμ⟩ := theorem_2_5_positive_principal hA
  have h : μ = lam := le_antisymm
    (hlam.2 μ v (positive_ne_zero hv) he)
    (by obtain ⟨u,hu0,heu⟩ := hlam.1; exact hμ.2 lam u hu0 heu)
  subst μ
  exact positive_eigenvalue_simple hA hv he

/-- ANNS II.2.5(ii): a nonnegative matrix has a nonnegative principal eigenvalue. -/
theorem theorem_2_5_nonnegative {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    (hdiag : ∀ i, 0 ≤ A i i) {lam : ℝ} (hlam : GreatestEigenvalue A lam) : 0 ≤ lam := by
  obtain ⟨μ,v,hv,he,hμ⟩ := theorem_2_5_positive_principal hA
  have h : μ = lam := le_antisymm
    (hlam.2 μ v (positive_ne_zero hv) he)
    (by obtain ⟨u,hu0,heu⟩ := hlam.1; exact hμ.2 lam u hu0 heu)
  subst μ
  let i : ι := Classical.arbitrary ι
  have hn : 0 ≤ (A.mulVec v) i := by
    apply Finset.sum_nonneg
    intro j _
    apply mul_nonneg _ (le_of_lt (hv j))
    by_cases hij : i = j
    · subst j; exact hdiag i
    · exact hA.offdiag_nonneg i j hij
  rw [he] at hn
  exact (mul_nonneg_iff_of_pos_right (hv i)).mp hn

/-- ANNS II.2.5(iv): any strictly positive eigenvector has the principal eigenvalue.
No sign hypothesis on that eigenvalue is needed. -/
theorem theorem_2_5_positive_unique {A : Matrix ι ι ℝ} (hA : GraphMatrix A)
    {lam : ℝ} (hlam : GreatestEigenvalue A lam)
    {μ : ℝ} {u : ι → ℝ} (hu : Positive u) (heu : EigenAt A μ u) : μ = lam := by
  obtain ⟨ν,v,hv,he,hν⟩ := theorem_2_5_positive_principal hA
  have hνlam : ν = lam := le_antisymm
    (hlam.2 ν v (positive_ne_zero hv) he)
    (by obtain ⟨w,hw0,hew⟩ := hlam.1; exact hν.2 lam w hw0 hew)
  subst ν
  have hdot := dot_eigen hA.symmetric he u
  rw [heu, dotProduct_smul] at hdot
  exact mul_right_cancel₀ (ne_of_gt (positive_dot hv hu)) hdot

/-- ANNS Theorem II.2.5, collecting all four clauses in a single entry point.
Complex eigenvalues are represented as roots of the complexified characteristic polynomial. -/
theorem theorem_2_5 {A : Matrix ι ι ℝ} (hA : GraphMatrix A) (hdiag : ∀ i, 0 ≤ A i i) :
    (∀ z : ℂ, (A.map (fun x : ℝ => (x : ℂ))).charpoly.IsRoot z → z.im = 0) ∧
    ∃ lam, GreatestEigenvalue A lam ∧ 0 ≤ lam ∧ A.charpoly.rootMultiplicity lam = 1 ∧
      (∃! v : ι → ℝ, Positive v ∧ EigenAt A lam v ∧ ‖v‖ = 1) ∧
      (∀ μ u, Positive u → EigenAt A μ u → μ = lam) := by
  refine ⟨fun _ hz => theorem_2_5_real_roots hA hz, ?_⟩
  obtain ⟨lam,hlam,hv⟩ := theorem_2_5_normalized hA
  exact ⟨lam,hlam,theorem_2_5_nonnegative hA hdiag hlam,theorem_2_5_simple hA hlam,hv,
    fun _ _ hu heu => theorem_2_5_positive_unique hA hlam hu heu⟩

end ANNS.ChapterII
