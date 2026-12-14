module

public import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # ANNS I.5.3: the fraction field of a localization

The Appendix's universal-property solution. We construct the algebra structure of
`Frac(R)` over the localization, so users do not need to supply this structure.
-/

@[expose] public section

namespace ANNS.ChapterI

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]
variable (S : Submonoid R) [IsLocalization S A]

/-- I.5.3: localizing a domain away from zero again gives a domain. -/
theorem miniExercise_5_3_domain (hS : S ≤ nonZeroDivisors R) : IsDomain A :=
  IsLocalization.isDomain_of_le_nonZeroDivisors A hS

/-- I.5.3: the canonical `R`-algebra isomorphism `Frac(R) ≃ Frac(S⁻¹R)`. -/
noncomputable def miniExercise_5_3 (hS : S ≤ nonZeroDivisors R) :
    FractionRing R ≃ₐ[R] FractionRing A := by
  let f : A →ₐ[R] FractionRing R := IsLocalization.liftAlgHom
    (M := S) (f := Algebra.ofId R (FractionRing R))
    (fun s => IsLocalization.map_units (FractionRing R) ⟨s.1, hS s.2⟩)
  letI : Algebra A (FractionRing R) := f.toRingHom.toAlgebra
  letI : IsScalarTower R A (FractionRing R) :=
    IsScalarTower.of_algebraMap_eq (fun r => (f.commutes r).symm)
  letI := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization S A (FractionRing R)
  exact (IsLocalization.algEquiv (nonZeroDivisors A) (FractionRing R)
    (FractionRing A)).restrictScalars R

/-- The canonical isomorphism fixes the original ring. -/
theorem miniExercise_5_3_algebraMap (hS : S ≤ nonZeroDivisors R) (r : R) :
    miniExercise_5_3 (A := A) S hS (algebraMap R (FractionRing R) r) =
      algebraMap R (FractionRing A) r := (miniExercise_5_3 S hS).commutes r

/-- The Appendix's embedding `a/b ↦ (a/1)/(b/1)` between the two fraction fields. -/
theorem miniExercise_5_3_fraction [IsDomain A] (hS : S ≤ nonZeroDivisors R) (a b : R) :
    miniExercise_5_3 (A := A) S hS
      (algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b) =
      algebraMap R (FractionRing A) a / algebraMap R (FractionRing A) b := by
  rw [map_div₀, miniExercise_5_3_algebraMap, miniExercise_5_3_algebraMap]

end ANNS.ChapterI
