module

public import ANNS.ChapterI.PowerSeriesCompletion
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # The local-ring assertions in ANNS I.5.18

The completion, Noetherianity, units, maximal ideal and residue field are proved.
The remaining assertions are proved in `FormalPowerSeriesGraded`,
`FormalPowerSeriesHilbert`, `FormalPowerSeriesDimension`, and
`FormalPowerSeriesPrimeChain`.
-/

@[expose] public noncomputable section

namespace ANNS.ChapterI

/-- I.5.18: formal power series in finitely many variables are Noetherian. -/
theorem example_5_18_noetherian (n : ℕ) :
    IsNoetherianRing (MvPowerSeries (Fin n) ℂ) := inferInstance

/-- I.5.18: they form a local ring. -/
theorem example_5_18_local (n : ℕ) :
    IsLocalRing (MvPowerSeries (Fin n) ℂ) := inferInstance

/-- The unit criterion is exactly nonvanishing of the constant coefficient. -/
theorem example_5_18_units (n : ℕ) (p : MvPowerSeries (Fin n) ℂ) :
    IsUnit p ↔ MvPowerSeries.constantCoeff p ≠ 0 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

/-- The maximal ideal consists precisely of the series with zero constant term. -/
theorem example_5_18_maximal (n : ℕ) :
    IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) =
      RingHom.ker MvPowerSeries.constantCoeff := by
  ext p
  simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, RingHom.mem_ker,
    example_5_18_units, not_not]

/-- Constant coefficient induces the claimed residue-field isomorphism. -/
def example_5_18_residue (n : ℕ) :
    (MvPowerSeries (Fin n) ℂ ⧸ RingHom.ker
      (MvPowerSeries.constantCoeff : MvPowerSeries (Fin n) ℂ →+* ℂ)) ≃+* ℂ := by
  let f : MvPowerSeries (Fin n) ℂ →+* ℂ := MvPowerSeries.constantCoeff
  let g : ℂ → MvPowerSeries (Fin n) ℂ := MvPowerSeries.C
  exact RingHom.quotientKerEquivOfRightInverse (f := f) (g := g)
    (fun z => MvPowerSeries.constantCoeff_C z)

end ANNS.ChapterI
