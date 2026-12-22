module

public import ANNS.ChapterIII.FiberPullProduct

/-! # ANNS III.2.209. Bilinearity and passage through base coboundaries. -/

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

theorem cup_add_right : cupCycle P y (g + g') = cupCycle P y g + cupCycle P y g' := by
  apply Scalar.ext_cycle
  intro i j z hi hj
  rw [cup_entry P _ _ hi hj,Scalar.entry_add _ _ _ _ hi hj,cup_entry P _ _ hi hj,
    cup_entry P _ _ hi hj,map_add,ContinuousMap.add_apply,mul_add]

theorem cup_smul_right : cupCycle P y (c • g) = c • cupCycle P y g := by
  apply Scalar.ext_cycle
  intro i j z hi hj
  rw [cup_entry P _ _ hi hj,Scalar.entry_smul _ _ _ _ hi hj,cup_entry P _ _ hi hj,
    map_smul,ContinuousMap.smul_apply,smul_eq_mul,mul_left_comm]

def cupLinear (A : Opens ℂ) : BaseCycles P →ₗ[ℂ] Sections P A →ₗ[ℂ] Cycles P A where
  toFun t :=
    { toFun := cupCycle P t
      map_add' := cup_add_right P t
      map_smul' := fun a s => cup_smul_right P t s a }
  map_add' t v := LinearMap.ext (cup_add_left P t v)
  map_smul' a t := LinearMap.ext (fun s => cup_smul_left P t s a)

def projectLinear (A : Opens ℂ) : Cycles P A →ₗ[ℂ] HOne P A where
  __ := project P A
  map_smul' := Scalar.classMap_smul P.total (complex P) (patch_cover P A)

def cupClass (A : Opens ℂ) : BaseCycles P →ₗ[ℂ] Sections P A →ₗ[ℂ] HOne P A :=
  (LinearMap.llcomp ℂ (Sections P A) (Cycles P A) (HOne P A) (projectLinear P A)).comp
    (cupLinear P A)

theorem cupClass_apply :
    cupClass P A y g = project P A (cupCycle P y g) := rfl

abbrev BaseZero := Scalar.cochains B (baseSpace (B := B)) P.U 0

def cupPrimitive (v : BaseZero P) : Cochain P A 0 :=
  Scalar.vertices P.total (complex P) (U := patch P A)
    fun i => Scalar.make P.total (complex P) (patch P A i)
      (fun z => Scalar.extend B _ (Scalar.component B _ v i) z.proj *
        Scalar.extend P.total (complex P) g z)
      (fun z hz => ((Scalar.good B _ (Scalar.component B _ v i) hz.2).comp (P.projection z)).smul
        (Scalar.good P.total (complex P) g hz.1))

theorem primitive_value (v : BaseZero P) (i : P.I) (z : patch P A i) :
    readZero P (cupPrimitive P g v) i z =
      Scalar.value B _ (Scalar.component B _ v i) ⟨z.val.proj,z.property.2⟩ *
        values P A g ⟨z.val,z.property.1⟩ := by
  unfold readZero cupPrimitive
  rw [Scalar.vertices_apply]
  exact congrArg₂ (fun a b : ℂ => a * b)
    (Scalar.extend_eq B _ (Scalar.component B _ v i) ⟨z.val.proj,z.property.2⟩)
    (Scalar.extend_eq P.total (complex P) g ⟨z.val,z.property.1⟩)

theorem cup_boundary (v : BaseZero P) (d : Scalar.differential B _ P.U 0 v = y.val) :
    differential P A 0 (cupPrimitive P g v) = (cupCycle P y g).val := by
  apply ext_one
  intro i j z
  rw [readOne_delta,primitive_value,primitive_value,← sub_mul]
  have a := Scalar.delta_values B (baseSpace (B := B)) v i j
    ⟨z.val.proj,z.property.1.2,z.property.2.2⟩
  rw [d] at a
  rw [← a]
  refine Eq.trans ?_ (read_cup P y g i j z).symm
  unfold entry
  rw [Scalar.entry_eq B _ y z.property.1.2 z.property.2.2]
  rfl

end ANNS.ChapterIII.FiberExpansion.Line
