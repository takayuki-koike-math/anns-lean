module

public import ANNS.ChapterIII.FlatDisplayBall
public import ANNS.ChapterIII.FlatHodgeFiltration
public import ANNS.ChapterIII.DolbeaultGrothendieckSmooth

/-! # ANNS III.2.126. Extension and detection of a total form in a single chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


namespace DeRham
variable {l a d : ℕ}
set_option synthInstance.maxHeartbeats 240000

open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open ANNS (LinearOpenPresheaf)
open Dolbeault
set_option maxHeartbeats 1300000


variable (a : P.Display)

theorem extend_column {v : Column a.domain r} (hv : ∀ i, v i ∈ totalDegree a.domain k) :
    ∃ y : Pieces P a.base k, (assemble P a.base k y).val ⟨a,le_rfl⟩ = v := by
  let y : Pieces P a.base k := fun i ↦
    a.assemble (typeColumn i.val (k-i.val) v) (part_type i.val (k-i.val) v)
  refine ⟨y,?_⟩
  rw [assemble_at]
  exact (Finset.sum_congr rfl (fun i _ ↦ a.assemble_column _ (part_type i.val (k-i.val) v))).trans
    (parts_sum hv)

theorem column_ext {v w : P.MixedForm a.base}
    (e : v.val ⟨a,le_rfl⟩ = w.val ⟨a,le_rfl⟩) : v = w := by
  apply Subtype.ext
  funext c
  rw [P.mixed_change v c.val a c.property le_rfl c.property,
    P.mixed_change w c.val a c.property le_rfl c.property,e]

theorem on_ball {y : P.MixedForm a.base} (hm : h.M a = 1)
    (hc : Convex ℝ (a.domain : Set (H a.dim))) (hx : x ∈ a.base)
    (ht : y ∈ totalFormsE P a.base (k+1)) (he : h.connection.D a.base y = 0) :
    ∃ w : Pieces P a.base k, h.connection.D a.base (assemble P a.base k w) = y := by
  have hs := hc.starConvex (a.to_domain hx)
  let v := y.val ⟨a,le_rfl⟩
  have hdeg (i) : v i ∈ totalDegree a.domain (k+1) := ht ⟨a,le_rfl⟩ i
  have hcl (i) : Bidegree.d (direction a.domain) (v i) = 0 := by
    have H := D_column h (a := ⟨a,le_rfl⟩) hm y i
    rw [he] at H
    exact H.symm
  obtain ⟨w,hw⟩ := extend_column a (v := fun i ↦ Radial.homotopy hs k (v i))
    (fun i ↦ Radial.homotopy_total hs (hdeg i))
  refine ⟨w,column_ext a (funext fun i ↦ ?_)⟩
  rw [D_column h (a := ⟨a,le_rfl⟩) hm,hw]
  exact Radial.primitive hs (hdeg i) (hcl i)

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
