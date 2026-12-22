module

public import ANNS.ChapterIII.FiberLineRestriction
public import ANNS.ChapterIII.FiberUnionDerived

/-! # ANNS III.2.206–209. Right-derived first classes of product-chart representatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2510000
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

abbrev HOne (A : Opens ℂ) := Scalar.cohomology P.total (domain P A) 1

abbrev oneScalars (A : Opens ℂ) : Module ℂ (HOne P A) :=
  Scalar.scalars P.total (domain P A) 1

def restrictOne (d : D ≤ A) : HOne P A →+ HOne P D :=
  Bump.restriction (complex P) (Scalar.unitSheaf P.total) (domain_mono P d) 1

def fromCochain (t : Cochain P A 1) (k : differential P A 1 t = 0) : HOne P A :=
  UnionOne.derived (X := OkaSpace.analytic (complex P)) (Scalar.unitSheaf P.total)
    (patch_cover P A) t k

theorem fromCochain_zero (t : Cochain P A 1) (k : differential P A 1 t = 0) :
    fromCochain P t k = 0 ↔ ∃ v, differential P A 0 v = t :=
  UnionOne.derived_zero (X := OkaSpace.analytic (complex P)) (Scalar.unitSheaf P.total)
    (patch_cover P A) t k

theorem fromCochain_eq (t s : Cochain P A 1)
    (k : differential P A 1 t = 0) (l : differential P A 1 s = 0) :
    fromCochain P t k = fromCochain P s l ↔ ∃ v, differential P A 0 v = t - s :=
  UnionOne.derived_eq (X := OkaSpace.analytic (complex P)) (Scalar.unitSheaf P.total)
    (patch_cover P A) t s k l

theorem fromCochain_restrict (t : Cochain P A 1) (k : differential P A 1 t = 0)
    (d : D ≤ A) {v : Cochain P D 1} (l : differential P D 1 v = 0)
    (e : pull (Scalar.ab P.total (complex P)).obj (subpatch P d) 1 t = v) :
    restrictOne P d (fromCochain P t k) = fromCochain P v l := by
  subst v
  exact UnionOne.derived_restrict (X := OkaSpace.analytic (complex P))
    (Scalar.unitSheaf P.total) (subpatch P d) (patch_cover P A) (patch_cover P D)
    (domain_mono P d) t k

variable (p : Represents P a)

def firstClass (f : Overlap.Cocycle B (adjust a u) A F) : HOne P A :=
  fromCochain P _ (closed P u h r p f)

theorem first_zero (f : Overlap.Cocycle B (adjust a u) A F) :
    firstClass P u h r p f = 0 ↔ Overlap.Exact B (adjust a u) A F :=
  (fromCochain_zero P _ _).trans (write_boundary P u h r p f.hol)

theorem first_eq (f : Overlap.Cocycle B (adjust a u) A F)
    (g : Overlap.Cocycle B (adjust a u) A G) :
    firstClass P u h r p f = firstClass P u h r p g ↔
      Overlap.Exact B (adjust a u) A (fun i j x w => F i j x w - G i j x w) :=
  (fromCochain_eq P _ _ _ _).trans (write_difference P u h r p f.hol g.hol)

theorem first_restrict (f : Overlap.Cocycle B (adjust a u) A F)
    (q : Radial D) (d : D ≤ A) :
    restrictOne P d (firstClass P u h r p f) = firstClass P u h q p (f.restrict d) :=
  fromCochain_restrict P _ (closed P u h r p f) d (closed P u h q p (f.restrict d))
    (writeOne_pull P u h r p q d f.hol)

end ANNS.ChapterIII.FiberExpansion.Line
