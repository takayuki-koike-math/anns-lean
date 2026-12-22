module

public import ANNS.ChapterIII.CupLocalProduct
public import ANNS.ChapterIII.ChernSecondLift

/-! # ANNS III.2, (202)–(203). The two Stokes equalities for a normalized Chern form -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory Set Function Filter MeasureTheory TopologicalSpace
open scoped ContDiff Classical Topology Simplicial TensorProduct
open ANNS ANNS.SimplexCurrents ANNS.SimplexFormStokes
open ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
namespace ANNS.ChapterIII.IntersectionCup

variable {n m p q r : ℕ} {Ω : Opens (H n)}

open ComplexGeometry ComplexGeometry.HolBundle ComplexGeometry.HolBundle.Presentation
open Bidegree.WithFrame.Connection Bundle
open ComplexGeometry.ChernProduct
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open ANNS.Integral.SimplicialCochains
open scoped Bundle Manifold
variable {M : TopCat.{0}} {A : Atlas M}
    {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}
    {U W : Opens M} {s : ModelSpace p → M}

variable {Y : SSet.{0}}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Matrix
attribute [local instance] OrderedCech.has_ext

namespace Diagram
variable (D : Diagram A Y) (C : P.LogCover) (h : P.Metric) {η : ScalarForm A}

theorem chern_stokes (hd : ClosedTest η) (x : Y _⦋p+1⦌) (i : C.I)
    (hi : Fits (D.param x) (C.W i)) :
    D.periods (p+1) (wedge (curvature h) η) x =
      differential Y ℂ p (D.periods p (localProduct (C.primitive h i) η)) x := by
  let a := (C.chart i).cut (C.W i)
  have ha : Fits (D.param x) a.base := fun _ hx => ⟨C.subordinate i (hi hx),hi hx⟩
  have he : a.base ≤ C.W i := (C.chart i).cut_in _
  rw [D.local_stokes x a ha he _ hd,C.d_primitive,D.local_res x a ha he,
    D.local_global x a ha]
  rfl

theorem edge_stokes (hd : ClosedTest η) (x : Y _⦋p+1⦌) (t : Fin 2 → C.I)
    (ht : Fits (D.param x) (C.pair t)) :
    D.periods (p+1) (localProduct (C.primitive h (t 0)) η) x -
      D.periods (p+1) (localProduct (C.primitive h (t 1)) η) x =
    differential Y ℂ p (D.periods p (localProduct (C.edgeReal t) η)) x := by
  let a := (C.chart (t 0)).cut (C.pair t)
  have ha : Fits (D.param x) a.base := fun _ hx => ⟨C.subordinate _ (ht hx 0),ht hx⟩
  have he : a.base ≤ C.pair t := (C.chart (t 0)).cut_in _
  rw [D.local_stokes x a ha he _ hd,← C.primitive_difference,D.local_sub x a ha he,
    D.local_res x a ha he,D.local_res x a ha he]

end Diagram

end ANNS.ChapterIII.IntersectionCup
