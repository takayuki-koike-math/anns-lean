module

public import ANNS.ChapterI.HilbertOperators
public import ANNS.ChapterI.HilbertComponentExact

/-! # Hilbert--Serre rationality, ANNS I.5.16

Induction on commuting homogeneous generators, using their actual kernels and
cokernels. The numerator has integer coefficients. No rationality assertion
is taken as an external input.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

open DirectSum

universe u v

variable (K : Type u) [Field K]

/-- Hilbert--Serre for a Noetherian family of commuting homogeneous operators. -/
theorem operators_hasNumerator (m : ℕ) :
    ∀ (M : Type v) [AddCommGroup M] [Module K M]
      (ℳ : ℕ → Submodule K M) [Decomposition ℳ] [∀ n, Module.Finite K (ℳ n)]
      (T : Fin m → Module.End K M) (w : Fin m → ℕ),
      (∀ i j y, T i (T j y) = T j (T i y)) →
      WellFoundedGT (InvariantSubmodule T) →
      (∀ i n, ∀ x ∈ ℳ n, T i x ∈ ℳ (n + w i)) →
      HasNumerator (dimensionSeries (fun n => Module.finrank K (ℳ n)))
        (∏ i, (1 - Polynomial.X ^ w i)) := by
  induction m with
  | zero =>
    intro M _ _ ℳ _ _ T w _ h _
    let : Module.Finite K M := invariant_finite_empty T h
    obtain ⟨f, hf⟩ := finite_dimensionSeries_polynomial ℳ
    exact ⟨f, by simpa using hf.symm⟩
  | succ m ih =>
    intro M _ _ ℳ _ _ T w hcomm hnoeth hdegree
    have hker : ∀ i, ∀ y ∈ (T 0).ker, T i y ∈ (T 0).ker := by
      intro i y hy
      change T 0 (T i y) = 0
      rw [hcomm, LinearMap.mem_ker.mp hy, map_zero]
    have hrange : ∀ i, ∀ y ∈ (T 0).range, T i y ∈ (T 0).range := by
      rintro i y ⟨z, rfl⟩
      exact ⟨T i z, hcomm 0 i z⟩
    let ℳk := submoduleDegree ℳ (T 0).ker
    let ℳq := quotientDegree ℳ (T 0).range
    let Tk := restrictOperators T (T 0).ker hker
    let Tq := quotientOperators T (T 0).range hrange
    let : Decomposition ℳk := (submodule_isInternal ℳ (T 0).ker
      (homogeneous_kernel ℳ (w 0) (T 0) (hdegree 0))).chooseDecomposition
    let : Decomposition ℳq := (quotient_isInternal ℳ (T 0).range
      (homogeneous_range ℳ (w 0) (T 0) (hdegree 0))).chooseDecomposition
    let : ∀ n, Module.Finite K (ℳk n) := submoduleDegree_finite ℳ (T 0).ker
    let : ∀ n, Module.Finite K (ℳq n) := quotientDegree_finite ℳ (T 0).range
    have hk0 : Tk 0 = 0 := by
      apply LinearMap.ext
      intro y
      exact Subtype.ext y.property
    have hq0 : Tq 0 = 0 := by
      apply LinearMap.ext
      intro y
      obtain ⟨z, rfl⟩ := (T 0).range.mkQ_surjective y
      exact (Submodule.Quotient.mk_eq_zero (T 0).range).mpr ⟨z, rfl⟩
    have hkn := invariant_noetherian_tail Tk
      (invariant_noetherian_submodule T hnoeth (T 0).ker hker) hk0
    have hqn := invariant_noetherian_tail Tq
      (invariant_noetherian_quotient T hnoeth (T 0).range hrange) hq0
    have hkc : ∀ i j y, Tk i (Tk j y) = Tk j (Tk i y) := by
      intro i j y
      exact Subtype.ext (hcomm i j y.val)
    have hqc : ∀ i j y, Tq i (Tq j y) = Tq j (Tq i y) := by
      intro i j y
      obtain ⟨z, rfl⟩ := (T 0).range.mkQ_surjective y
      exact congrArg (T 0).range.mkQ (hcomm i j z)
    have hkd : ∀ i n, ∀ y ∈ ℳk n, Tk i y ∈ ℳk (n + w i) := by
      intro i n y hy
      exact hdegree i n y.val hy
    have hqd : ∀ i n, ∀ y ∈ ℳq n, Tq i y ∈ ℳq (n + w i) := by
      rintro i n y ⟨z, hz, rfl⟩
      exact Submodule.mem_map_of_mem (f := (T 0).range.mkQ) (hdegree i n z hz)
    have hk := ih (T 0).ker ℳk (fun i => Tk i.succ) (fun i => w i.succ)
      (fun i j => hkc i.succ j.succ) hkn (fun i => hkd i.succ)
    have hq := ih (M ⧸ (T 0).range) ℳq (fun i => Tq i.succ) (fun i => w i.succ)
      (fun i j => hqc i.succ j.succ) hqn (fun i => hqd i.succ)
    rw [Fin.prod_univ_succ]
    exact hasNumerator_step _ _ _ _ (w 0)
      (subquotient_series_recurrence ℳ (w 0) (T 0) (hdegree 0)) hq hk

section Algebra

variable {K} {A M : Type v} [CommRing A] [Algebra K A]
variable [AddCommGroup M] [Module K M] [Module A M] [IsScalarTower K A M]

/-- Hilbert--Serre for a Noetherian module over an algebra with specified
homogeneous generators. Only the action on the graded module needs to be supplied. -/
theorem module_hasNumerator [IsNoetherian A M]
    (ℳ : ℕ → Submodule K M) [Decomposition ℳ] [∀ n, Module.Finite K (ℳ n)]
    {m : ℕ} (x : Fin m → A) (w : Fin m → ℕ)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤)
    (hdegree : ∀ i n, ∀ y ∈ ℳ n, x i • y ∈ ℳ (n + w i)) :
    HasNumerator (dimensionSeries (fun n => Module.finrank K (ℳ n)))
      (∏ i, (1 - Polynomial.X ^ w i)) := by
  apply operators_hasNumerator K m M ℳ (scalarOperators (K := K) (M := M) x) w
  · intro i j y
    exact smul_comm (x i) (x j) y
  · exact invariant_noetherian_of_generators x hgen
  · exact hdegree

end Algebra

variable {K} {A : Type v} [CommRing A] [Algebra K A]

/-- I.5.16: integer Hilbert--Serre numerator for a graded Noetherian algebra. -/
theorem algebra_hasNumerator [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] [∀ n, Module.Finite K (𝒜 n)]
    {m : ℕ} (x : Fin m → A) (w : Fin m → ℕ)
    (hx : ∀ i, x i ∈ 𝒜 (w i)) (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    HasNumerator (series 𝒜) (∏ i, (1 - Polynomial.X ^ w i)) := by
  apply module_hasNumerator 𝒜 x w hgen
  intro i n y hy
  simpa only [smul_eq_mul, add_comm] using SetLike.mul_mem_graded (hx i) hy

end ANNS.Hilbert
