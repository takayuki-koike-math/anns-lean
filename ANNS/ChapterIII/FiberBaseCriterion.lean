module

public import ANNS.ChapterIII.FiberBaseCoefficient

/-! # ANNS III.2.209. Separate cohomology classes by coefficients in the actual one-dimensional base group. -/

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

variable [CompactSpace X] [ConnectedSpace X]
variable {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
include k

theorem term_eq (ht : ¬ IsOfFinAddOrder (line P)) (H : Overlap.Inside A A (alpha P h))
    (c y : HOne P A) :
    c = y ↔ constantTerm P u h r p l c = constantTerm P u h r p l y :=
  (zero_degree P u h r p l k ht H c y).trans
    (baseCoeff_iff P u h r p l (Overlap.untwisted_zero _) r c y).symm

theorem term_eq_after (ht : ¬ IsOfFinAddOrder (line P)) (H : Overlap.Inside A D (alpha P h))
    (q : Radial D) (c y : HOne P A) :
    restrictOne P H.1 c = restrictOne P H.1 y ↔
      constantTerm P u h r p l c = constantTerm P u h r p l y :=
  (zero_degree_after P u h r p l k ht q H c y).trans
    (baseCoeff_iff P u h r p l (Overlap.untwisted_zero _) r c y).symm

theorem periodic_eq (hm : 0 < m) (ord : addOrderOf (line P) = m) (t : Trivializes P u m)
    (c y : HOne P A) :
    c = y ↔ ∀ n : ℤ, ∀ d : (m : ℤ) ∣ n,
      baseCoeff P u h r p l c (Overlap.untwisted_period (t.normalized p h) d) =
        baseCoeff P u h r p l y (Overlap.untwisted_period (t.normalized p h) d) := by
  rw [coeff_periodic P u h r p l k hm ord t]
  exact forall_congr' fun _ => forall_congr' fun d =>
    (baseCoeff_iff P u h r p l (Overlap.untwisted_period (t.normalized p h) d) r c y).symm

theorem periodic_coord_eq (w : BaseBasis P l) (hm : 0 < m) (ord : addOrderOf (line P) = m)
    (t : Trivializes P u m) (c y : HOne P A) :
    c = y ↔ ∀ n : ℤ, ∀ d : (m : ℤ) ∣ n,
      w.basis (baseCoeff P u h r p l c (Overlap.untwisted_period (t.normalized p h) d)) =
        w.basis (baseCoeff P u h r p l y (Overlap.untwisted_period (t.normalized p h) d)) := by
  rw [periodic_eq P u h r p l k hm ord t]
  exact forall_congr' fun _ => forall_congr' fun _ => w.basis.injective.eq_iff.symm

end ANNS.ChapterIII.FiberExpansion.Line
