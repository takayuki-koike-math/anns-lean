module

public import ANNS.ChapterI.OpenDeRhamComplex
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Ordinary de Rham cohomology of an open domain

The complex uses actual smooth alternating forms and the exterior derivative. Boundaries in degree zero are zero; all degrees are
represented uniformly by their complex-linear quotient.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TopologicalSpace

namespace ANNS.OpenDeRham

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U : Opens E)

def cycles (p : ℕ) : Submodule ℂ (Space (F := F) U p) := (d (F := F) U p).ker

instance (p : ℕ) : AddCommGroup (cycles (F := F) U p) := (cycles (F := F) U p).addCommGroup
instance (p : ℕ) : Module ℂ (cycles (F := F) U p) := (cycles (F := F) U p).module

def boundary (p : ℕ) : Space (F := F) U p →ₗ[ℂ] cycles (F := F) U (p+1) :=
  (d U p).codRestrict _ (fun η ↦ OpenEuclideanForms.d_square U η)

def boundaries : (p : ℕ) → Submodule ℂ (cycles (F := F) U p)
  | 0 => ⊥
  | p+1 => (boundary U p).range

def Cohomology (p : ℕ) := cycles (F := F) U p ⧸ boundaries (F := F) U p

instance (p : ℕ) : AddCommGroup (Cohomology (F := F) U p) :=
  Submodule.Quotient.addCommGroup _

instance (p : ℕ) : Module ℂ (Cohomology (F := F) U p) :=
  Submodule.Quotient.module _

def classOf (p : ℕ) : cycles (F := F) U p →ₗ[ℂ] Cohomology (F := F) U p :=
  (boundaries (F := F) U p).mkQ

theorem classOf_surjective (p : ℕ) : Function.Surjective (classOf (F := F) U p) :=
  (boundaries (F := F) U p).mkQ_surjective

theorem classOf_eq_iff (p : ℕ) (η ζ : cycles (F := F) U p) :
    classOf U p η=classOf U p ζ ↔ η-ζ ∈ boundaries (F := F) U p :=
  Submodule.Quotient.eq _

def zeroEquiv : Cohomology (F := F) U 0 ≃ₗ[ℂ] OpenEuclideanForms.ZeroCohomology (F := F) U :=
  Submodule.quotEquivOfEqBot _ rfl

def positiveEquiv (p : ℕ) : Cohomology (F := F) U (p+1) ≃ₗ[ℂ]
    OpenEuclideanForms.PositiveCohomology (F := F) U p :=
  LinearEquiv.refl ℂ _

end ANNS.OpenDeRham
