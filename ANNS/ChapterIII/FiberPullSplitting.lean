module

public import ANNS.ChapterIII.FiberPullCoefficient

/-! # ANNS III.2.209. Constant-term extraction splits pullback, and all multiples of the order have the prescribed coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2820000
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
variable {n : ℤ} (e : Overlap.Untwisted (adjust a u) n)
variable {φ : ℂ → ℂ}

theorem term_pull (x₀ : BaseOne B) :
    constantTerm P u h r p l (pullBase P l A x₀) = x₀ := by
  have t := cup_coefficient P u h r p l (const P A 1) (Overlap.untwisted_zero _)
    x₀ (fiber_const P u 1 A) (fun _ _ => analyticAt_const)
  simp only [expand_constant r,ite_true,one_smul] at t
  exact t

include h r in
theorem pull_injective : Injective (pullBase P l A) := by
  obtain ⟨a,g⟩ := represents h
  exact (show LeftInverse (constantTerm P 0 h r g l) (pullBase P l A)
    from term_pull P 0 h r g l).injective

theorem term_onto : Surjective (constantTerm P u h r p l) :=
  fun z => ⟨_,term_pull P u h r p l z⟩

theorem periodic_coefficient (x₀ : BaseOne B) (hm : 0 < m) (t : Trivializes P u m)
    (d : (m : ℤ) ∣ n) (b : Kazama.Space (powerImage A hm)) :
    baseCoeff P u h r p l (cup P l A x₀ (t.pull hm r b))
      (Overlap.untwisted_period (t.normalized p h) d) =
    expand A (Kazama.extend (Kazama.values A (powerPull A hm b))) n • x₀ :=
  cup_coefficient P u h r p l _ _ x₀ (fiber_power P u r hm t b) (Kazama.analytic _)

end ANNS.ChapterIII.FiberExpansion.Line


