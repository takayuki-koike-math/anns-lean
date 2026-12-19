module

public import ANNS.ChapterIII.FlatSectionValues

/-! # ANNS III.2.126. Characterization of the horizontal sections by local constancy of the coefficients -/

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

include g in
theorem closed_of_parallel {v : P.Form U 0 0} {f : ∀ y : U, V y.val}
    (hv : P.Represents f v) (hp : LocallyParallel (P := P) f) :
    u.metric.connection.D U (P.asMixed U 0 0 v) = 0 := by
  apply local_zero g u.metric
  intro x hx
  obtain ⟨a,ha⟩ := inside P hx
  obtain ⟨i,hi⟩ := P.cover x
  let c : P.Inside U := ⟨adapted a.val i,le_trans inf_le_left a.property⟩
  have hcx : x ∈ c.val.base := ⟨ha,hi⟩
  refine ⟨c,⟨c.val.e x,c.val.to_domain hcx⟩,c.val.e.left_inv (c.val.source hcx),?_⟩
  funext j
  obtain ⟨t,ht⟩ := zero_form.mp (v.property.2 c.val c.property j)
  obtain ⟨w,hw,he⟩ := hp a.val i c.property j
  have e : t = w := by
    apply scalar_ext
    intro z hz
    have hy := c.val.from_domain hz
    have hval := (value_in_frame hv a.val i c.property j ht hy).trans (hw _ hy).symm
    change t.val (c.val.e (c.val.e.symm z)) = w.val (c.val.e (c.val.e.symm z)) at hval
    rwa [c.val.e.right_inv hz.1] at hval
  have hd : Bidegree.d (direction c.val.domain) (Connection.scalar c.val.domain t) = 0 := by
    rw [e,derivative_zero_iff]
    intro z hz
    have hh : w.val =ᶠ[𝓝 z] fun _ ↦ w.val z := he z hz
    rw [hh.fderiv_eq,fderiv_const_apply]
  rw [ht] at hd
  have hc := (D_column u.metric (a := c) (u.identity_matrix a.val i)
      (P.asMixed U 0 0 v) j).trans hd
  rw [values,hc,map_zero]
  rfl

include g in
theorem parallel_iff (f : P.SmoothSection U) :
    LocallyParallel (P := P) f.val ↔ u.metric.connection.D U
      (P.asMixed U 0 0 (P.smoothEquiv U f)) = 0 :=
  ⟨closed_of_parallel g u (P.smoothEquiv_eval f),parallel_of_closed u (P.smoothEquiv_eval f)⟩

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
