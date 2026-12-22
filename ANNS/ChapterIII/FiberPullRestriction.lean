module

public import ANNS.ChapterIII.FiberPullDescent

/-! # ANNS III.2.209. Restriction takes the product class to the product with the restricted function. -/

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

variable (d : D ≤ A) (v : Sections P D) (x₀ : BaseOne B)

def Agrees (d : D ≤ A) (g : Sections P A) (v : Sections P D) : Prop :=
  ∀ x : domain P D, values P D v x = values P A g ⟨x.val,domain_mono P d x.property⟩

theorem cup_cochain_restrict (a : Agrees P d g v) :
    OrderedCech.pull (Scalar.ab P.total (complex P)).obj (subpatch P d) 1 (cupCochain P y g) =
      cupCochain P y v := by
  apply ext_one
  intro i j x
  refine (Scalar.pull_values P.total (complex P) (subpatch P d) (cupCochain P y g) i j x).trans ?_
  refine (read_cup P y g i j
    ⟨x.val,(subpatch P d).le i x.property.1,(subpatch P d).le j x.property.2⟩).trans ?_
  rw [read_cup]
  exact congrArg (fun c => entry P y i j x.val.proj * c) (a ⟨x.val,x.property.1.1⟩).symm

theorem cup_restrict (a : Agrees P d g v) :
    restrictOne P d (cup P l A x₀ g) = cup P l D x₀ v := by
  obtain ⟨y,rfl⟩ := base_surjective P l x₀
  rw [cup_apply,cup_apply]
  exact fromCochain_restrict P _ (cup_closed P y g) d (cup_closed P y v)
    (cup_cochain_restrict P y g d v a)

theorem pull_restrict : restrictOne P d (pullBase P l A x₀) = pullBase P l D x₀ :=
  cup_restrict P l _ d _ x₀ (fun _ => rfl)

end ANNS.ChapterIII.FiberExpansion.Line
