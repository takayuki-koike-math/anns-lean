module

public import ANNS.ChapterIII.FiberRepresentedClass

/-! # ANNS III.2.206. Vanishing on the bundle or after shrinking, for represented right-derived classes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2490000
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

abbrev Leray (A : Opens ℂ) :=
  OrderedCech.Comparison.Along.OnUnion (Scalar.ab P.total (complex P)) (patch P A)

theorem represented_of_leray (l : Leray P A) (c : HOne P A) : Represented P A c := by
  obtain ⟨z,hz⟩ := UnionOne.into_surj (X := OkaSpace.analytic (complex P))
    (Scalar.unitSheaf P.total) (patch_cover P A) l c
  obtain ⟨v,k,rfl⟩ := cl_surj z
  exact ⟨v,k,hz⟩

theorem coeff_of_firstClass (f : Overlap.Cocycle B (adjust a u) A F)
    (n : ℤ) :
    coefficient P u h r p (c := firstClass P u h r p f) ⟨_,closed P u h r p f,rfl⟩ n =
      coeffClass P u r p f n := coefficient_apply P u h r p _ f rfl n

theorem class_necessary {c : HOne P A} (w : Represented P A c) (e : c = 0) :
    CoefficientZero P u h r p w := by
  obtain ⟨F,f,k⟩ := exists_formula P u h r p w
  intro n
  rw [coefficient_apply P u h r p w f k n]
  exact necessary P u h r p f (k.trans e) n

variable [CompactSpace X] [ConnectedSpace X] (hn : ¬ IsOfFinAddOrder (line P))
include hn

theorem same_class_criterion {c : HOne P A} (w : Represented P A c)
    (k : Overlap.Inside A A (alpha P h)) : c = 0 ↔ CoefficientZero P u h r p w := by
  refine ⟨class_necessary P u h r p w,?_⟩
  intro t
  obtain ⟨F,f,e⟩ := exists_formula P u h r p w
  refine e.symm.trans ((same_domain P u h r p hn f k).mpr ?_)
  intro n
  exact (coefficient_apply P u h r p w f e n).symm.trans (t n)

theorem class_full {c : HOne P A} (w : Represented P A c) (k : alpha P h = 1) :
    c = 0 ↔ CoefficientZero P u h r p w :=
  same_class_criterion P u h r p hn w (by rw [k];exact Overlap.Inside.full r)

open Kazama

theorem class_plane {c : HOne P ⊤} (w : Represented P ⊤ c) (k : 0 < alpha P h) :
    c = 0 ↔ CoefficientZero P u h Laurent.plane p w :=
  same_class_criterion P u h Laurent.plane p hn w (Overlap.Inside.plane k)

theorem class_star {c : HOne P starPlane} (w : Represented P starPlane c)
    (k : 0 < alpha P h) : c = 0 ↔ CoefficientZero P u h Laurent.punctured p w :=
  same_class_criterion P u h Laurent.punctured p hn w (Overlap.Inside.punctured k)

theorem class_disc (b : Bool) {R S : ℝ} (hr : 0 < R) (hs : 0 < S) (k : S ≤ alpha P h * R)
    {c : HOne P (disc b R)} (w : Represented P (disc b R) c) :
    restrictOne P (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 k).1 c = 0 ↔
      CoefficientZero P u h (Laurent.disk b hr) p w :=
  vanishing_criterion P u h (Laurent.disk b hr) p hn w (Laurent.disk b hs)
    (Overlap.Inside.disk b hr hs (alpha_bounds P h hn).2 k)

end ANNS.ChapterIII.FiberExpansion.Line
