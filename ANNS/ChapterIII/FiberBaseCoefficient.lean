module

public import ANNS.ChapterIII.FiberPlaneBase
public import ANNS.ChapterIII.FiberDegreeComparison

/-! # ANNS III.2.209. The untwisted coefficient in H¹(Y,O), independent of Čech representative and natural under restriction. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2730000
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
variable {n : ℤ} (e : Overlap.Untwisted (adjust a u) n)
variable (f : Overlap.Cocycle B (adjust a u) A F) (q : Radial D)

abbrev part (f : Overlap.Cocycle B (adjust a u) A F)
    (e : Overlap.Untwisted (adjust a u) n) : BaseCycles P :=
  Overlap.degree (baseSpace (B := B)) r f e

theorem part_value (hi : x ∈ P.U i) (hj : x ∈ P.U j) :
    Scalar.entry B (baseSpace (B := B)) (part P u r f e) i j x = Overlap.coefficients A F n i j x :=
  Overlap.degree_value _ r f e hi hj

theorem part_eq (g : Overlap.Cocycle B (adjust a u) D G) :
    baseProjection P l (part P u r f e) = baseProjection P l (part P u q g e) ↔
      coeffClass P u r p f n = coeffClass P u q p g n :=
  Overlap.degree_eq _ r q (global_leray P l) f g e (cover P) (adjust_closed p.closed u)

theorem part_zero :
    baseProjection P l (part P u r f e) = 0 ↔ coeffClass P u r p f n = 0 :=
  Overlap.degree_zero _ r (global_leray P l) f e (cover P) (adjust_closed p.closed u)

def baseCoeff (c : HOne P A) (e : Overlap.Untwisted (adjust a u) n) : BaseOne B :=
  baseProjection P l (part P u r (formula P u h r p l c).choose_spec.choose e)

theorem baseCoeff_formula :
    baseCoeff P u h r p l (firstClass P u h r p f) e = baseProjection P l (part P u r f e) :=
  (part_eq P u r p l e _ r f).mpr (independent P u h r p _ f
    (formula P u h r p l _).choose_spec.choose_spec n)

theorem baseCoeff_iff (c : HOne P A) (y : HOne P D) :
    baseCoeff P u h r p l c e = baseCoeff P u h q p l y e ↔
      coeff P u h r p l c n = coeff P u h q p l y n := by
  obtain ⟨F,t,rfl⟩ := formula P u h r p l c
  obtain ⟨G,s,rfl⟩ := formula P u h q p l y
  rw [baseCoeff_formula,baseCoeff_formula,coeff_formula,coeff_formula]
  exact part_eq P u r p l e t q s

theorem baseCoeff_zero (c : HOne P A) :
    baseCoeff P u h r p l c e = 0 ↔ coeff P u h r p l c n = 0 := by
  obtain ⟨F,t,rfl⟩ := formula P u h r p l c
  rw [baseCoeff_formula,coeff_formula]
  exact part_zero P u r p l e t

theorem baseCoeff_natural (d : D ≤ A) (c : HOne P A) :
    baseCoeff P u h q p l (restrictOne P d c) e = baseCoeff P u h r p l c e :=
  (baseCoeff_iff P u h q p l e r _ _).mpr (coeff_natural P u h r p l q d c n)

abbrev constantTerm (c : HOne P A) :=
  baseCoeff P u h r p l c (Overlap.untwisted_zero _)

end ANNS.ChapterIII.FiberExpansion.Line

