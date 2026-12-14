import ANNS.ChapterI.PuncturedAngularBasis
import ANNS.ChapterI.StandardCubeCohomology
import ANNS.ChapterI.CompactMayerVietorisQuotients
import ANNS.ChapterI.OpenMayerVietorisQuotients

/-! Actual period coordinates, standard cubes and both Mayer-Vietoris sequences. -/

noncomputable section
open ANNS TopologicalSpace CategoryTheory

example (c : PuncturedDeRham.FirstCohomology) :
    c=(PuncturedDeRham.firstCohomologyEquiv c/(2*Real.pi : ℂ)) •
      PuncturedDeRham.angularClass := PuncturedDeRham.class_eq_period_smul c

example : ∃ b : Module.Basis (Fin 1) ℂ PuncturedDeRham.FirstCohomology,
    ∀ i,b i=PuncturedDeRham.angularClass := PuncturedDeRham.miniExercise_I_8_48_iii

example : CompactDeRham.Cohomology (F := ℂ) (CompactCube.standardDomain 3) 3 ≃ₗ[ℂ] ℂ :=
  CompactCube.standardTopEquiv ℂ 3

example : Subsingleton
    (CompactDeRham.Cohomology (F := ℂ) (CompactCube.standardDomain 3) 2) :=
  CompactCube.standard_off_top ℂ 3 2 (by decide)

example (U V : Opens (Fin 2 → ℝ)) :
    (CompactFormInclusion.shortComplex (F := ℂ) U V).ShortExact :=
  CompactFormInclusion.shortComplex_shortExact U V

example (U V : Opens (Fin 2 → ℝ)) (p : ℕ) :
    (ShortComplex.mk _ _ (CompactFormInclusion.difference_connecting (F := ℂ) U V p)).Exact :=
  CompactFormInclusion.exact_at_union U V p

#check PuncturedDeRham.period_zero_iff_exact
#check CompactFormPullback.cohomologyEquiv
#check CompactFormInclusion.exact_at_intersection
#check CompactFormInclusion.exact_at_pair

example (U V : Opens (Fin 2 → ℝ)) (p : ℕ) :
    (CompactFormInclusion.differenceOnQuotients (F := ℂ) U V p).range=
      (CompactFormInclusion.connectingOnQuotients U V p).ker :=
  CompactFormInclusion.exact_quotients_at_union U V p

example (U V : Opens (Fin 2 → ℝ)) :
    (OpenFormRestriction.shortComplex (F := ℂ) U V).ShortExact :=
  OpenFormRestriction.shortComplex_shortExact U V

example (U V : Opens (Fin 2 → ℝ)) (p : ℕ) :
    (OpenFormRestriction.differenceOnQuotients (F := ℂ) U V p).range=
      (OpenFormRestriction.connectingOnQuotients U V p).ker :=
  OpenFormRestriction.exact_quotients_at_intersection U V p

example (U V : Opens (Fin 2 → ℝ)) (p : ℕ) :
    (OpenFormRestriction.connectingOnQuotients (F := ℂ) U V p).range=
      (OpenFormRestriction.diagonalOnQuotients U V (p+1)).ker :=
  OpenFormRestriction.exact_quotients_at_union U V p

example (U : Opens (Fin 2 → ℝ)) :
    OpenDeRham.Cohomology (F := ℂ) U 0 ≃ₗ[ℂ] OpenEuclideanForms.ZeroCohomology (F := ℂ) U :=
  OpenDeRham.zeroEquiv U

example (U : Opens (Fin 2 → ℝ)) (p : ℕ) :
    OpenDeRham.Cohomology (F := ℂ) U (p+1) ≃ₗ[ℂ]
      OpenEuclideanForms.PositiveCohomology (F := ℂ) U p :=
  OpenDeRham.positiveEquiv U p

example (U V : Opens (Fin 2 → ℝ)) :
    Function.Injective (OpenFormRestriction.diagonalOnQuotients (F := ℂ) U V 0) :=
  OpenFormRestriction.diagonal_zero_injective U V

example (U V : Opens (Fin 2 → ℝ)) :
    Function.Injective (CompactFormInclusion.diagonalOnQuotients (F := ℂ) U V 0) :=
  CompactFormInclusion.diagonal_zero_injective U V
