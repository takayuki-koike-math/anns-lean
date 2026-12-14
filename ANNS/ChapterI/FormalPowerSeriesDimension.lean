module

public import ANNS.ChapterI.FormalLocalRing
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.PowerSeries.Ideal

/-! # Krull dimension of formal power series, ANNS I.5.18

We use the non-zero-divisor dimension theorem already proved in mathlib.
This gives the dimension directly, without accepting the Hilbert--Samuel
dimension theorem as an additional input.
-/

@[expose] public noncomputable section

namespace ANNS.FormalPowerSeries

variable (R : Type*) [CommRing R]

/-- The kernel of the constant coefficient map in one variable is `(X)`. -/
theorem constantCoeff_kernel :
    RingHom.ker (PowerSeries.constantCoeff : PowerSeries R →+* R) =
      Ideal.span {PowerSeries.X} := by
  ext p
  simp only [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]

/-- Dividing by the variable gives the coefficient ring. -/
def quotientVariable :
    (PowerSeries R ⧸ Ideal.span {(PowerSeries.X : PowerSeries R)}) ≃+* R :=
  (Ideal.quotEquivOfEq (constantCoeff_kernel R).symm).trans
    (RingHom.quotientKerEquivOfRightInverse (f := (PowerSeries.constantCoeff : PowerSeries R →+* R))
      (g := PowerSeries.C) (fun r => PowerSeries.constantCoeff_C r))

/-- Adjoining a formal variable to a Noetherian local ring raises dimension by one. -/
theorem krullDim_succ [IsNoetherianRing R] [IsLocalRing R] :
    ringKrullDim (PowerSeries R) = ringKrullDim R + 1 := by
  have hx : (PowerSeries.X : PowerSeries R) ∈ IsLocalRing.maximalIdeal (PowerSeries R) := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, PowerSeries.isUnit_iff_constantCoeff]
    simp
  have hreg : (PowerSeries.X : PowerSeries R) ∈ nonZeroDivisors (PowerSeries R) :=
    MvPowerSeries.X_mem_nonZeroDivisors
  have h := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors hreg hx
  rw [ringKrullDim_eq_of_ringEquiv (quotientVariable R)] at h
  exact h.symm

/-- The multivariate dimension computation over any field, including zero variables. -/
theorem krullDim_eq (K : Type*) [Field K] (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) K) = n := by
  induction n with
  | zero =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.isEmptyEquiv (Fin 0) K).toRingEquiv]
    exact ringKrullDim_eq_zero_of_field K
  | succ n ih =>
    rw [ringKrullDim_eq_of_ringEquiv (MvPowerSeries.finSuccEquiv K n).toRingEquiv,
      krullDim_succ, ih]
    norm_cast

end ANNS.FormalPowerSeries

namespace ANNS.ChapterI

/-- The Krull dimension assertion of I.5.18. -/
theorem example_5_18_dimension (n : ℕ) :
    ringKrullDim (MvPowerSeries (Fin n) ℂ) = n :=
  FormalPowerSeries.krullDim_eq ℂ n

end ANNS.ChapterI
