module

public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # The graded-algebra groundwork for ANNS I.5.16

Positive-weight homogeneous generators give finite-dimensional homogeneous
components. Their dimensions define the actual Hilbert series. The full
Hilbert--Serre theorem is proved in `HilbertSerre` and `HilbertRational`.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

variable {K A ι : Type*} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
variable (w : ι → ℕ) (x : ι → A) (hx : ∀ i, x i ∈ 𝒜 (w i))

section Generators

include hx

/-- Evaluation at homogeneous generators preserves the weighted degree. -/
theorem aeval_mem {n : ℕ} (p : MvPolynomial ι K)
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule K w n) :
    MvPolynomial.aeval x p ∈ 𝒜 n := by
  classical
  nth_rw 1 [← p.support_sum_monomial_coeff]
  rw [map_sum]
  apply Submodule.sum_mem
  intro d hd
  rw [MvPolynomial.aeval_monomial, ← Algebra.smul_def]
  apply (𝒜 n).smul_mem
  have hdegree : Finsupp.weight w d = n := hp (MvPolynomial.mem_support_iff.mp hd)
  change (∑ k ∈ d.support, d k • w k) = n at hdegree
  have hprod := SetLike.prod_pow_mem_graded 𝒜 w x d (F := d.support) (fun i _ => hx i)
  simpa only [Finsupp.prod, hdegree] using hprod

/-- The polynomial presentation, with its grading recorded explicitly. -/
def gradedEvaluation : MvPolynomial.weightedHomogeneousSubmodule K w →+*ᵍ 𝒜 where
  toRingHom := (MvPolynomial.aeval x).toRingHom
  map_mem := aeval_mem 𝒜 w x hx _

/-- Evaluation restricted to a fixed homogeneous component. -/
def componentEvaluation (n : ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule K w n →ₗ[K] 𝒜 n where
  toFun p := ⟨MvPolynomial.aeval (R := K) x p.val, aeval_mem 𝒜 w x hx p.val p.property⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.aeval (R := K) x) p.val q.val)
  map_smul' r p := Subtype.ext (map_smul (MvPolynomial.aeval (R := K) x) r p.val)

/-- A surjective homogeneous polynomial presentation is surjective in every degree. -/
theorem componentEvaluation_surjective
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) (n : ℕ) :
    Function.Surjective (componentEvaluation 𝒜 w x hx n) := by
  let := MvPolynomial.weightedGradedAlgebra K w
  have hq : Function.Surjective (MvPolynomial.aeval (R := K) x) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, hgen]
  intro y
  obtain ⟨p, hp⟩ := hq y.val
  refine ⟨DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule K w) p n, ?_⟩
  apply Subtype.ext
  change gradedEvaluation 𝒜 w x hx
      (DirectSum.decompose (MvPolynomial.weightedHomogeneousSubmodule K w) p n) = y.val
  rw [map_directSumDecompose (MvPolynomial.weightedHomogeneousSubmodule K w) 𝒜]
  change (DirectSum.decompose 𝒜 (MvPolynomial.aeval x p) n : A) = y.val
  rw [hp]
  exact DirectSum.decompose_of_mem_same 𝒜 y.property

/-- The finite-dimensionality assertion preceding ANNS I.5.16, over any field. -/
theorem component_finite [Finite ι] (hw : ∀ i, w i ≠ 0)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) (n : ℕ) : Module.Finite K (𝒜 n) := by
  have : Module.Finite K (MvPolynomial.weightedHomogeneousSubmodule K w n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg K w hw n)
  exact Module.Finite.of_surjective (componentEvaluation 𝒜 w x hx n)
    (componentEvaluation_surjective 𝒜 w x hx hgen n)

end Generators

/-- The Hilbert series of a grading with finite-dimensional components. -/
def series [∀ n, Module.Finite K (𝒜 n)] : PowerSeries ℤ :=
  PowerSeries.mk fun n => (Module.finrank K (𝒜 n) : ℤ)

omit [GradedAlgebra 𝒜] in
theorem series_coeff [∀ n, Module.Finite K (𝒜 n)] (n : ℕ) :
    PowerSeries.coeff n (series 𝒜) = (Module.finrank K (𝒜 n) : ℤ) :=
  PowerSeries.coeff_mk _ _

end ANNS.Hilbert
