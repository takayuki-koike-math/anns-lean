import ANNS.ChapterIII.FlatFiberLimits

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
variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))

open ANNS.ChapterIII.FiberExpansion.Sharp OrderedCech.TopologicalComparison
variable {ρ R S : ℝ} (b : Critical (adjust a u) A ρ)

example : LimitOfBoundaries P (criticalCycle P u h r p b) := limit_boundary P u h r p b

example [Countable P.I] (l : Leray P A) :
    let _ := cycleTopology P A
    let _ := Line.oneTopology P A
    Topology.IsQuotientMap (project P A) := project_quotient P l

section SharpLimits

variable [Finite P.I] (g : Good P.U)

example (e : alpha P h = 0) :
    ∃ v : HOne P ⊤, Nonseparated P v ∧
      ∀ D : Opens ℂ, Radial D → Nonseparated P (restrictOne P (le_top : D ≤ ⊤) v) := by
  obtain ⟨t,_,_,n,j⟩ := Line.asymptotic P u h p hn g e
  exact ⟨_,n,j⟩

example (e : alpha P h = 0) (hr : 0 < R) (c : Bool) :
    let _ := Line.oneTopology P (disc c R)
    ¬ T2Space (HOne P (disc c R)) ∧ ¬ FiniteDimensional ℂ (HOne P (disc c R)) := by
  obtain ⟨t,_,_,_,j⟩ := Line.asymptotic P u h p hn g e
  exact (j _ (Laurent.disk c hr)).2.2

example (e : alpha P h = 0) :
    let _ := Line.oneTopology P starPlane
    ¬ T2Space (HOne P starPlane) ∧ ¬ FiniteDimensional ℂ (HOne P starPlane) := by
  obtain ⟨t,_,_,_,j⟩ := Line.asymptotic P u h p hn g e
  exact (j _ Laurent.punctured).2.2

example (hp : 0 < alpha P h) (e : alpha P h < 1) (hr : 0 < R) :
    ∃ v : HOne P (disc false R), Nonseparated P v ∧
      (∀ c : Bool, ∀ S : ℝ, 0 < S → ∀ d : S ≤ R, restrictOne P (subdisk c d) v = 0 ↔
        S ≤ alpha P h * R) ∧
      ∀ c : Bool, Nonseparated P (restrictOne P (subdisk c (le_refl R)) v) := by
  obtain ⟨t,_,_,n,_,j,w⟩ := Line.intermediate P u h p hn g hp e hr
  exact ⟨_,n,j,fun c => w c R (mul_lt_of_lt_one_left hr e) le_rfl⟩

end SharpLimits

section PlaneCoordinates

variable (l : PlaneCover P)
example : Leray P A := bundle_leray P h r l

example (c : HOne P A) : ∃ F, ByFormula P u h r p c F := formula P u h r p l c

example [Countable P.I] :
    let _ := cycleTopology P A
    let _ := Line.oneTopology P A
    Topology.IsQuotientMap (project P A) := quotient_coordinates P h r l

example (d : D ≤ A) (c : HOne P A) (n : ℤ) :
    coeff P u h q p l (restrictOne P d c) n = coeff P u h r p l c n :=
  coeff_natural P u h r p l q d c n

example (c : HOne P A) (e : alpha P h = 1) :
    c = 0 ↔ ∀ n, coeff P u h r p l c n = 0 :=
  coeff_full P u h r p hn l c e

example (b : Bool) {R S : ℝ} (hr : 0 < R) (hs : 0 < S) (v : S ≤ alpha P h * R)
    (c : HOne P (disc b R)) :
    restrictOne P (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 v).1 c = 0 ↔
      ∀ n, coeff P u h (Laurent.disk b hr) p l c n = 0 :=
  coeff_disk P u h p hn l b hr hs v c

end PlaneCoordinates
