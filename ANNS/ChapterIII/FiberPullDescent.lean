module

public import ANNS.ChapterIII.FiberPullLinear

/-! # ANNS III.2.209. Bilinear pullback times multiplication on II.3.61 itself. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars
variable (y y' : BaseCycles P) (g g' : Sections P A) (c : ℂ)

theorem cup_zero (d : baseProjection P l y = 0) : cupClass P A y g = 0 := by
  obtain ⟨v,hv⟩ := (Scalar.globalClass_zero B _ (global_leray P l) y).mp d
  rw [cupClass_apply]
  exact (Scalar.classMap_zero P.total (complex P) (patch_cover P A) _).mpr
    ⟨cupPrimitive P g v,cup_boundary P y g v hv⟩

theorem cup_eq (d : baseProjection P l y = baseProjection P l y') :
    cupClass P A y = cupClass P A y' := by
  rw [← sub_eq_zero,← map_sub]
  exact LinearMap.ext fun t => cup_zero P l _ t ((map_sub _ _ _).trans (sub_eq_zero.mpr d))

def liftBase (x : BaseOne B) : BaseCycles P := (base_surjective P l x).choose

theorem liftBase_apply (x : BaseOne B) :
    baseProjection P l (liftBase P l x) = x := (base_surjective P l x).choose_spec

def cup (A : Opens ℂ) : BaseOne B →ₗ[ℂ] Sections P A →ₗ[ℂ] HOne P A where
  toFun x := cupClass P A (liftBase P l x)
  map_add' x x' := by
    rw [← map_add]
    apply cup_eq P l
    rw [map_add,liftBase_apply,liftBase_apply,liftBase_apply]
  map_smul' a x := by
    rw [RingHom.id_apply,← map_smul]
    apply cup_eq P l
    rw [map_smul,liftBase_apply,liftBase_apply]

theorem cup_apply : cup P l A (baseProjection P l y) g = project P A (cupCycle P y g) :=
  congrArg (fun q : Sections P A →ₗ[ℂ] HOne P A => q g)
    (cup_eq P l _ _ (liftBase_apply P l (baseProjection P l y)))

def pullBase (A : Opens ℂ) : BaseOne B →ₗ[ℂ] HOne P A :=
  (cup P l A).flip (const P A 1)

theorem pull_apply : pullBase P l A (baseProjection P l y) =
    project P A (cupCycle P y (const P A 1)) :=
  cup_apply P l y _

theorem cup_basis (w : BaseBasis P l) (x : BaseOne B) :
    cup P l A x g = w.basis x • project P A (cupCycle P w.generator g) := by
  have e : w.basis x • baseProjection P l w.generator = x := by
    apply w.basis.injective
    rw [map_smul,show w.basis (baseProjection P l w.generator) = 1 from w.unit,
      smul_eq_mul,mul_one]
  rw [← cup_apply,← LinearMap.smul_apply,← map_smul,e]

end ANNS.ChapterIII.FiberExpansion.Line
