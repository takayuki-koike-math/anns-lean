module

public import ANNS.ChapterI.NormalQuotient
public import ANNS.ChapterIII.AdjunctionReal

/-! # ANNS III.2.145 and Exercise III.3(i). The quotient used in I.8.4 recovers the underlying real normal fiber -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas ANNS.NormalTube
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X) (y : Y)

abbrev realImage (y : Y) : Submodule ℝ (realTangent a (F y)) :=
  letI := a.charted
  letI := b.charted
  tangentImage (H 1) (H 2) F y

abbrev realNormal (y : Y) := realTangent a (F y) ⧸ realImage a b F y

def underlying (a : A.Pure 2) (b : B.Pure 1) (F : Y → X) (y : Y) := normalFiber a b F y

instance : AddCommGroup (underlying a b F y) :=
  inferInstanceAs (AddCommGroup (normalFiber a b F y))

instance : Module ℂ (underlying a b F y) :=
  inferInstanceAs (Module ℂ (normalFiber a b F y))

instance : Module ℝ (underlying a b F y) := Module.compHom _ (algebraMap ℝ ℂ)

instance : IsScalarTower ℝ ℂ (underlying a b F y) :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

def realProjection : realTangent a (F y) →ₗ[ℝ] underlying a b F y where
  toFun v := project a b F y (toComplex a _ v)
  map_add' u v := by rw [map_add,map_add]
  map_smul' t v := by rw [toComplex_smul,map_smul]; rfl

theorem realProjection_surjective : Surjective (realProjection a b F y) :=
  (Submodule.mkQ_surjective (LinearMap.range (inclusionMap a b F y))).comp
    (toComplex a (F y)).surjective

variable {F} (f : B.Regular A F)

include f in
theorem real_kernel :
    realImage a b F y = LinearMap.ker (realProjection a b F y) := by
  ext v
  change v ∈ LinearMap.range (realDifferential a b F y) ↔
    project a b F y (toComplex a (F y) v) = 0
  rw [project,← LinearMap.mem_ker,Submodule.ker_mkQ]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,(toComplex_derivative a b F f y w).symm⟩
  rintro ⟨w,hw⟩
  obtain ⟨u,rfl⟩ := (toComplex b y).surjective w
  exact ⟨u,(toComplex a _).injective ((toComplex_derivative a b F f y u).trans hw)⟩

def real_normal_iso (f : B.Regular A F) :
    realNormal a b F y ≃ₗ[ℝ] underlying a b F y :=
  (Submodule.quotEquivOfEq _ _ (real_kernel a b y f)).trans
    ((realProjection a b F y).quotKerEquivOfSurjective (realProjection_surjective a b F y))

theorem real_normal_project (v : realTangent a (F y)) :
    real_normal_iso a b y f ((realImage a b F y).mkQ v) = realProjection a b F y v := rfl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction