module

public import ANNS.ChapterIII.FiberPlaneLeray
public import ANNS.ChapterIII.FiberCoefficientDifference
public import ANNS.ChapterIII.FiberLineDerived

/-! # ANNS III.2.206 and 209. When the family of coefficient maps separates actual classes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2790000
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

def CoefficientTest (P : HolBundle.Presentation B V 1) (u : P.I → Torus)
    (a : Edges P.U Torus) (A : Opens ℂ) : Prop :=
  ∀ {F}, Overlap.Pairwise B P.U A F → Overlap.CoefficientsVanish B (adjust a u) A F →
    Overlap.Exact B (adjust a u) A F

theorem first_iff (f : Overlap.Cocycle B (adjust a u) A F)
    (g : Overlap.Cocycle B (adjust a u) A G) (k : CoefficientTest P u a A) :
    firstClass P u h r p f = firstClass P u h r p g ↔
      ∀ n, coeffClass P u r p f n = coeffClass P u r p g n := by
  refine ⟨independent P u h r p f g,fun e => (first_eq P u h r p f g).mpr ?_⟩
  exact k (f.hol.difference g.hol) ((f.equivalent (cover P) (adjust_closed p.closed u) g r).mp e)

theorem coeff_ext (k : CoefficientTest P u a A) (x y : HOne P A) :
    x = y ↔ ∀ n, coeff P u h r p l x n = coeff P u h r p l y n := by
  obtain ⟨F,f,rfl⟩ := formula P u h r p l x
  obtain ⟨G,g,rfl⟩ := formula P u h r p l y
  rw [first_iff P u h r p f g k]
  exact forall_congr' fun n => by rw [coeff_formula,coeff_formula]

theorem coeff_zero_iff (k : CoefficientTest P u a A) (x : HOne P A) :
    x = 0 ↔ ∀ n, coeff P u h r p l x n = 0 := by
  obtain ⟨F,f,rfl⟩ := formula P u h r p l x
  refine ⟨class_necessary P u h r p _,?_⟩
  intro z
  exact (first_zero P u h r p f).mpr (k f.hol ((allZero_iff P u r p f).mp
    (fun n => (coeff_formula P u h r p l f n).symm.trans (z n))))

variable [CompactSpace X] [ConnectedSpace X]
include p h r

theorem periodic_test (hm : 0 < m) (e : addOrderOf (line P) = m) (t : Trivializes P u m) :
    CoefficientTest P u a A := by
  intro F hf v
  have d : addOrderOf (classOf (cover P) (adjust a u) (adjust_closed p.closed u)) = m := by
    rw [adjust_class (cover P) p.closed,p.order,e]
  exact v.periodic (cover P) (adjust_closed p.closed u) hm d (t.normalized p h) hf r

theorem rate_test (hn : ¬ IsOfFinAddOrder (line P)) (k : Overlap.Inside A A (alpha P h)) :
    CoefficientTest P u a A := by
  intro F hf v
  rw [alpha_eq P u h p] at k
  exact v.solve (cover P) (adjust_closed p.closed u) (Overlap.coordinates B).equiv
    (Overlap.coordinates B).larger (nontorsion P u p hn) hf r r k

theorem full_test (hn : ¬ IsOfFinAddOrder (line P)) (e : alpha P h = 1) :
    CoefficientTest P u a A :=
  rate_test P u h r p hn (by rw [e];exact Overlap.Inside.full r)

end ANNS.ChapterIII.FiberExpansion.Line
