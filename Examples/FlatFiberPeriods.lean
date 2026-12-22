import ANNS.ChapterIII.FlatFiberPeriods

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open CategoryTheory TopologicalSpace ANNS.ChapterIII
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Laurent
open ANNS.ChapterIII.FiberExpansion.Line
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry.AnalyticGeometry ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
variable [T2Space X] [SecondCountableTopology X] (h : P.IsUnitaryFlat)
variable (p : Line.Represents P a) (r : Radial A) (q : Radial D)
variable {F G : P.I → P.I → X → ℂ → ℂ}
variable (f : Overlap.Cocycle B (adjust a u) A F) (g : Overlap.Cocycle B (adjust a u) A G)
attribute [local instance] Line.oneScalars

open ANNS.ChapterIII.Kazama
variable {m : ℕ} (l : PlaneCover P)
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (v : BaseBasis P l)

variable (y : BaseCycles P) (s : Sections P A) (t' : Sections P D) (x₀ : BaseOne B)

example : cup P l A (baseProjection P l y) s = project P A (cupCycle P y s) :=
  cup_apply P l y s

example : constantTerm P u h r p l (pullBase P l A x₀) = x₀ :=
  term_pull P u h r p l x₀

include h r in
example : Function.Injective (pullBase P l A) := pull_injective P h r l

example (d : D ≤ A) : restrictOne P d (pullBase P l A x₀) = pullBase P l D x₀ :=
  pull_restrict P l d x₀

example (d : D ≤ A) (e : Agrees P d s t') :
    restrictOne P d (cup P l A x₀ s) = cup P l D x₀ t' :=
  cup_restrict P l s d t' x₀ e

example (hm : 0 < m) (t : Trivializes P u m) {n : ℤ} (d : (m : ℤ) ∣ n)
    (b : Space (powerImage A hm)) :
    baseCoeff P u h r p l (cup P l A x₀ (t.pull hm r b))
      (Overlap.untwisted_period (t.normalized p h) d) =
    expand A (Kazama.extend (Kazama.values A (powerPull A hm b))) n • x₀ :=
  periodic_coefficient P u h r p l x₀ hm t d b
