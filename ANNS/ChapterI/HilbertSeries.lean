module

public import ANNS.ChapterI.HilbertGrading
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.Polynomial.HilbertPoly

/-! # Exact-sequence calculations for ANNS I.5.16

The coefficients are actual dimensions of kernels and cokernels, including
the degrees below the shift. The polynomial numerator step is over `ℤ`.
These lemmas do not postulate Hilbert--Serre rationality.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

/-- The integer generating series of a sequence of natural numbers. -/
def dimensionSeries (a : ℕ → ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (a n : ℤ)

@[simp] theorem dimensionSeries_coeff (a : ℕ → ℕ) (n : ℕ) :
    PowerSeries.coeff n (dimensionSeries a) = (a n : ℤ) :=
  PowerSeries.coeff_mk _ _

/-- An eventually zero dimension sequence has a polynomial Hilbert series. -/
theorem dimensionSeries_polynomial (a : ℕ → ℕ) (N : ℕ)
    (ha : ∀ n, N ≤ n → a n = 0) :
    ∃ f : Polynomial ℤ, (f : PowerSeries ℤ) = dimensionSeries a := by
  refine ⟨(dimensionSeries a).trunc N, ?_⟩
  ext n
  by_cases hn : n < N
  · simp [PowerSeries.coeff_trunc, hn]
  · simp [PowerSeries.coeff_trunc, hn, ha n (by omega)]

section LinearMaps

variable {K : Type*} [Field K]
variable (V : ℕ → Type*) [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
variable [∀ n, Module.Finite K (V n)]
variable (d : ℕ) (f : ∀ n, V n →ₗ[K] V (n + d))

/-- Kernel dimensions of a homogeneous map of degree `d`. -/
def kernelDimensions (n : ℕ) : ℕ := Module.finrank K (LinearMap.ker (f n))

/-- Cokernel dimensions, with the untouched components below degree `d`. -/
def cokernelDimensions (n : ℕ) : ℕ :=
  if d ≤ n then Module.finrank K (V (n - d + d) ⧸ LinearMap.range (f (n - d)))
  else Module.finrank K (V n)

/-- The coefficientwise Euler-characteristic identity used by Hilbert--Serre. -/
theorem dimension_recurrence (n : ℕ) :
    (Module.finrank K (V (n + d)) : ℤ) - Module.finrank K (V n) =
      (cokernelDimensions V d f (n + d) : ℤ) - kernelDimensions V d f n := by
  have h₁ := (LinearMap.range (f n)).finrank_quotient_add_finrank
  have h₂ := LinearMap.finrank_range_add_finrank_ker (f n)
  have hq : cokernelDimensions V d f (n + d) =
      Module.finrank K (V (n + d) ⧸ LinearMap.range (f n)) := by
    rw [cokernelDimensions, ite_eq_left (Nat.le_add_left d n)]
    exact congrArg (fun j => Module.finrank K (V (j + d) ⧸ LinearMap.range (f j)))
      (Nat.add_sub_cancel_right n d)
  rw [hq]
  change _ = _ - (Module.finrank K (LinearMap.ker (f n)) : ℤ)
  omega

/-- The exact Hilbert-series identity, valid without injectivity of the map. -/
theorem series_recurrence :
    (1 - PowerSeries.X ^ d) * dimensionSeries (fun n => Module.finrank K (V n)) =
      dimensionSeries (cokernelDimensions V d f) -
        PowerSeries.X ^ d * dimensionSeries (kernelDimensions V d f) := by
  ext n
  rw [sub_mul, one_mul, map_sub, map_sub]
  simp only [dimensionSeries_coeff, PowerSeries.coeff_X_pow_mul']
  by_cases hn : d ≤ n
  · simp only [hn, ite_true]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + d := ⟨n - d, (Nat.sub_add_cancel hn).symm⟩
    have hv := congrArg (fun j => Module.finrank K (V j)) (Nat.add_sub_cancel_right k d)
    rw [hv, Nat.add_sub_cancel_right]
    exact dimension_recurrence V d f k
  · simp only [hn, ite_false, sub_zero, cokernelDimensions]

end LinearMaps

/-- Clearing a prescribed polynomial denominator is the integral form of
Hilbert--Serre's rationality assertion. -/
def HasNumerator (H : PowerSeries ℤ) (D : Polynomial ℤ) : Prop :=
  ∃ f : Polynomial ℤ, H * (D : PowerSeries ℤ) = (f : PowerSeries ℤ)

/-- The zero-variable base case. -/
theorem hasNumerator_one (a : ℕ → ℕ) (N : ℕ) (ha : ∀ n, N ≤ n → a n = 0) :
    HasNumerator (dimensionSeries a) 1 := by
  obtain ⟨f, hf⟩ := dimensionSeries_polynomial a N ha
  exact ⟨f, by simpa using hf.symm⟩

/-- One induction step: the numerator is `f_coker - X^d * f_ker`. -/
theorem hasNumerator_step (H Q T : PowerSeries ℤ) (D : Polynomial ℤ) (d : ℕ)
    (h : (1 - PowerSeries.X ^ d) * H = Q - PowerSeries.X ^ d * T)
    (hQ : HasNumerator Q D) (hT : HasNumerator T D) :
    HasNumerator H ((1 - Polynomial.X ^ d) * D) := by
  obtain ⟨q, hq⟩ := hQ
  obtain ⟨k, hk⟩ := hT
  refine ⟨q - Polynomial.X ^ d * k, ?_⟩
  push_cast
  calc
    H * ((1 - PowerSeries.X ^ d) * (D : PowerSeries ℤ)) =
        ((1 - PowerSeries.X ^ d) * H) * (D : PowerSeries ℤ) := by ring
    _ = (Q - PowerSeries.X ^ d * T) * (D : PowerSeries ℤ) := by rw [h]
    _ = Q * (D : PowerSeries ℤ) - PowerSeries.X ^ d * (T * (D : PowerSeries ℤ)) := by ring
    _ = (q : PowerSeries ℤ) - PowerSeries.X ^ d * (k : PowerSeries ℤ) := by rw [hq, hk]

section GradedAlgebra

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]
variable (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]

/-- Multiplication by a homogeneous element, restricted to each component. -/
def componentMultiply {d : ℕ} (x : A) (hx : x ∈ 𝒜 d) (n : ℕ) :
    𝒜 n →ₗ[K] 𝒜 (n + d) where
  toFun y := ⟨y.val * x, SetLike.mul_mem_graded y.property hx⟩
  map_add' y z := Subtype.ext (add_mul y.val z.val x)
  map_smul' r y := Subtype.ext (smul_mul_assoc r y.val x)

/-- Hilbert--Serre's exact-sequence calculation for the actual graded algebra. -/
theorem algebra_series_recurrence [∀ n, Module.Finite K (𝒜 n)]
    {d : ℕ} (x : A) (hx : x ∈ 𝒜 d) :
    (1 - PowerSeries.X ^ d) * series 𝒜 =
      dimensionSeries (cokernelDimensions (fun n => 𝒜 n) d
        (componentMultiply 𝒜 x hx)) -
      PowerSeries.X ^ d * dimensionSeries (kernelDimensions (fun n => 𝒜 n) d
        (componentMultiply 𝒜 x hx)) :=
  series_recurrence (fun n => 𝒜 n) d (componentMultiply 𝒜 x hx)

end GradedAlgebra

end ANNS.Hilbert
