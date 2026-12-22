module

public import ANNS.ChapterIII.FiberPlaneOpen
public import ANNS.ChapterIII.FiberPatchStein
public import ANNS.ChapterIII.FiberLineTopology

/-! # ANNS III.2.205–209. No Leray or representability hypotheses for the given coordinate covering. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2690000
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
open Sharp OrderedCech.TopologicalComparison Kazama
variable {ρ R S : ℝ}
variable (q : Critical (adjust a u) A ρ)

def PlaneCover : Prop := ∀ i, PlaneOpen B (P.U i)

omit [T2Space X] [SecondCountableTopology X] in
theorem planeCover_of_charts
    (z : ∀ i, ∃ c : Chart X, B.Admits c ∧ c.dim = 1 ∧ (P.U i : Set X) ⊆ c.e.source) :
    PlaneCover P := by
  intro i
  obtain ⟨c,k,d,v⟩ := z i
  exact PlaneOpen.of_chart k d v

abbrev baseSpace : IsComplexSpace B.object := example_2_31_i B.manifold

theorem stein_base (l : PlaneCover P) (i : P.I) : SteinSpace (baseOpen P i) :=
  (l i).stein (baseSpace (B := B))

theorem base_leray (l : PlaneCover P) :
    Along.OnUnion (Scalar.ab B (baseSpace (B := B))) P.U := by
  let S := baseSpace (B := B)
  exact Bumping.on_union (X := OkaSpace.analytic S) (M := Scalar.unitSheaf B)
    (OkaSpace.analytic S).coherent (fun i => Bump.stein_on_open S (stein_base P l i))

include h r in
theorem bundle_leray (l : PlaneCover P) : Leray P A := leray P h r (stein_base P l)

include h r in
theorem represented (l : PlaneCover P) (c : HOne P A) : Represented P A c :=
  represented_of_leray P (bundle_leray P h r l) c

theorem formula (l : PlaneCover P) (c : HOne P A) : ∃ F, ByFormula P u h r p c F :=
  exists_formula P u h r p (represented P h r l c)

include h r in
theorem quotient_coordinates [Countable P.I] (l : PlaneCover P) :
    let _ := cycleTopology P A
    let _ := oneTopology P A
    Topology.IsQuotientMap (project P A) :=
  project_quotient P (bundle_leray P h r l)

def coeff (l : PlaneCover P) (c : HOne P A) (n : ℤ) : target P u p n :=
  coefficient P u h r p (represented P h r l c) n

theorem coeff_formula (l : PlaneCover P) (f : Overlap.Cocycle B (adjust a u) A F) (n : ℤ) :
    coeff P u h r p l (firstClass P u h r p f) n = coeffClass P u r p f n :=
  coefficient_apply P u h r p _ f rfl n

theorem coeff_natural (l : PlaneCover P) (s : Radial D) (d : D ≤ A)
    (c : HOne P A) (n : ℤ) :
    coeff P u h s p l (restrictOne P d c) n = coeff P u h r p l c n :=
  coefficient_restriction P u h r p s d (represented P h r l c) n

variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))
include hn

theorem coeff_criterion (l : PlaneCover P) (c : HOne P A) (s : Radial D)
    (d : Overlap.Inside A D (alpha P h)) :
    restrictOne P d.1 c = 0 ↔ ∀ n, coeff P u h r p l c n = 0 :=
  vanishing_criterion P u h r p hn (represented P h r l c) s d

theorem coeff_full (l : PlaneCover P) (c : HOne P A) (e : alpha P h = 1) :
    c = 0 ↔ ∀ n, coeff P u h r p l c n = 0 :=
  class_full P u h r p hn (represented P h r l c) e

theorem coeff_disk (l : PlaneCover P) (b : Bool) (hr : 0 < R) (hs : 0 < S) (v : S ≤ alpha P h * R)
    (c : HOne P (disc b R)) :
    restrictOne P (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 v).1 c = 0 ↔
      ∀ n, coeff P u h (Laurent.disk b hr) p l c n = 0 :=
  class_disc P u h p hn b hr hs v (represented P h (Laurent.disk b hr) l c)

end ANNS.ChapterIII.FiberExpansion.Line

