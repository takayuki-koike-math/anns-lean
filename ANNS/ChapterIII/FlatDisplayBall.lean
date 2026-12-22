module

public import ANNS.ChapterIII.UnitaryConjugateOperators
public import ANNS.ChapterIII.DolbeaultChartRestriction
public import ANNS.ChapterIII.RadialHomotopy

/-! # ANNS III.2.126. The flat differential in a coordinate ball contained in a prescribed open set -/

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


open IsUnitaryFlat

theorem ball_frame (hx : x ∈ U) :
    ∃ a : P.Display, x ∈ a.base ∧ a.base ≤ U ∧ u.metric.M a = 1 ∧
      Convex ℝ (a.domain : Set (H a.dim)) := by
  obtain ⟨i,hi⟩ := P.cover x
  let c := (patch P i x).cut U
  have hc : x ∈ c.base := ⟨⟨A.mem x,hi⟩,hx⟩
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp c.domain.isOpen (c.e x) (c.to_domain hc)
  let D : Opens (H c.dim) := ⟨Metric.ball (c.e x) ε,Metric.isOpen_ball⟩
  obtain ⟨T,hT,e⟩ := c.cut_domain_exists (D := D) hb hc (Metric.mem_ball_self hε)
  let a := c.cut T
  have ha : a.base ≤ P.U i := fun _ h ↦ h.1.1.2
  have E : adapted a i = a := by
    change adapted a i = (c.cut T)
    unfold adapted
    congr 1
    exact inf_eq_left.mpr ha
  refine ⟨a,hT,(c.cut_le T).trans ((patch P i x).cut_in U),?_,?_⟩
  · have t := u.identity_matrix a i
    rwa [E] at t
  · have hc' : Convex ℝ (D : Set (H c.dim)) := convex_ball _ _
    rw [← e] at hc'
    exact hc'

theorem D_column {a : P.Inside U} (ha : h.M a.val = 1)
    (v : P.MixedForm U) (i : Fin r) :
    (h.connection.D U v).val a i =
      Bidegree.d (direction a.val.domain) (v.val a i) := by
  rw [mixed_decomposition,LinearMap.add_apply]
  change (Hodge.hol h U v).val a i + (anti P U v).val a i = _
  rw [Partners.hol_identity h ha]
  rfl

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
