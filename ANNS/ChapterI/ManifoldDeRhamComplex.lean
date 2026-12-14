module

public import ANNS.ChapterI.ManifoldDeRhamPeriods
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # The actual manifold de Rham complex, uniformly in every degree

Positive degrees are identified with the previously constructed topological
kernel/image quotient used by integration periods. Degree zero has zero
boundaries. The differential is the actual continuous exterior derivative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open CategoryTheory Bundle
open scoped ContDiff Manifold

namespace ANNS.ManifoldDeRham
open ManifoldExteriorDerivative

universe u v
variable {E : Type u} {M : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))

local instance instManifoldDeRhamComplex1 (p : ℕ) : NormedAddCommGroup (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldDeRhamComplex2 (p : ℕ) : NormedSpace ℂ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldDeRhamComplex3 (p : ℕ) : NormedSpace ℝ (DualFormBundle.Model (E := E) (Fin 1 → ℂ) (Fin p)) := inferInstance
local instance instManifoldDeRhamComplex4 (p : ℕ) : ∀ x,AddCommGroup (DualFormBundle.Fiber (E := E) (Trivial M (Fin 1 → ℂ)) (Fin p) x) :=
  fun _ ↦ inferInstance

abbrev Space (p : ℕ) := ManifoldSimplexCurrents.SmoothForms (m := p) A

def d (p : ℕ) : Space A p →ₗ[ℂ] Space A (p+1) := (smoothDCLM A).toLinearMap

theorem d_square (p : ℕ) (η : Space A p) : d A (p+1) (d A p η)=0 :=
  smoothD_square A η

def complex : CochainComplex (ModuleCat.{u} ℂ) ℕ :=
  CochainComplex.of (fun p ↦ ModuleCat.of ℂ (Space A p))
    (fun p ↦ ModuleCat.ofHom (d A p)) (fun p ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      exact d_square A p)

def cycles (p : ℕ) : Submodule ℂ (Space A p) := (d A p).ker

instance instManifoldDeRhamComplex5 (p : ℕ) : AddCommGroup (cycles A p) := (cycles A p).addCommGroup
instance instManifoldDeRhamComplex6 (p : ℕ) : Module ℂ (cycles A p) := (cycles A p).module

def boundary (p : ℕ) : Space A p →ₗ[ℂ] cycles A (p+1) :=
  (d A p).codRestrict _ (d_square A p)

def boundaries : (p : ℕ) → Submodule ℂ (cycles A p)
  | 0 => ⊥
  | p+1 => (boundary A p).range

def Cohomology (p : ℕ) := cycles A p ⧸ boundaries A p

instance instManifoldDeRhamComplex7 (p : ℕ) : AddCommGroup (Cohomology A p) := Submodule.Quotient.addCommGroup _
instance instManifoldDeRhamComplex8 (p : ℕ) : Module ℂ (Cohomology A p) := Submodule.Quotient.module _

def classOf (p : ℕ) : cycles A p →ₗ[ℂ] Cohomology A p := (boundaries A p).mkQ

theorem classOf_surjective (p : ℕ) : Function.Surjective (classOf A p) :=
  (boundaries A p).mkQ_surjective

theorem classOf_eq_iff (p : ℕ) (η ζ : cycles A p) :
    classOf A p η=classOf A p ζ ↔ η-ζ ∈ boundaries A p := Submodule.Quotient.eq _

def zeroEquiv : Cohomology A 0 ≃ₗ[ℂ] (smoothDCLM (p := 0) A).ker :=
  Submodule.quotEquivOfEqBot _ rfl

def positiveEquiv (p : ℕ) : Cohomology A (p+1) ≃ₗ[ℂ] PositiveCohomology A p :=
  LinearEquiv.refl ℂ _

end ANNS.ManifoldDeRham
