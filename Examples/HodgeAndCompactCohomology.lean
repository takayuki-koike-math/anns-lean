import ANNS.ChapterI.EuclideanScalarHodgeLaplacian
import ANNS.ChapterI.CompactCubeGenerator
import ANNS.ChapterI.CubeStandardCoordinates
import ANNS.ChapterI.OrdinaryCylinderCohomology

/-! Actual scalar Hodge operators and actual compact-support quotient examples. -/

noncomputable section
open ANNS TopologicalSpace
open scoped ContDiff

example (f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (x : Fin 3 → ℝ) :
    EuclideanHodge.scalarHodgeLaplacian 3 f x=
      -∑ i : Fin 3,fderiv ℝ (fun y ↦ fderiv ℝ f y (Pi.single i 1)) x (Pi.single i 1) :=
  EuclideanHodge.miniExercise_I_8_59 3 f (hf.contDiffAt.of_le (by simp))

example (U : Opens (Fin 2 → ℝ)) (p : ℕ) :
    CompactDeRham.Cohomology (F := ℂ) (CompactCylinder.cylinder U) (p+1) ≃ₗ[ℂ]
      CompactDeRham.Cohomology (F := ℂ) U p := CompactCylinder.cylinderEquiv U p

example : CompactDeRham.Cohomology (F := ℂ) (CompactCube.domain 3) 3 ≃ₗ[ℂ] ℂ :=
  CompactCube.topEquiv ℂ 3

example : Subsingleton (CompactDeRham.Cohomology (F := ℂ) (CompactCube.domain 3) 2) :=
  CompactCube.off_top_subsingleton ℂ 3 2 (by decide)

example : CompactCube.topEquiv ℂ 3
    (CompactDeRham.classOf (CompactCube.domain 3) 3 (CompactCube.topCycle ℂ 3 1))=1 :=
  CompactCube.topEquiv_topCycle ℂ 3 1

#check EuclideanHodge.codifferential_formal_adjoint
#check CompactCylinder.test_homotopy_identity
#check CompactCube.coordinateEquiv_image

example (U : Opens (Fin 2 → ℝ)) (p : ℕ) :
    OpenEuclideanForms.PositiveCohomology (F := ℂ) U p ≃ₗ[ℂ]
      OpenEuclideanForms.PositiveCohomology (F := ℂ) (CompactCylinder.cylinder U) p :=
  OrdinaryCylinder.positiveEquiv U

example (U : Opens (Fin 2 → ℝ)) :
    OpenEuclideanForms.ZeroCohomology (F := ℂ) U ≃ₗ[ℂ]
      OpenEuclideanForms.ZeroCohomology (F := ℂ) (CompactCylinder.cylinder U) :=
  OrdinaryCylinder.zeroEquiv U
