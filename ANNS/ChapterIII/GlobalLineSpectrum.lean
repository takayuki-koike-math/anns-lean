module

public import ANNS.ChapterIII.SpectrumComparison

/-! # ANNS III.2.109. Gluing the increasing curvature eigenvalues on an arbitrary pure-dimensional complex manifold -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

def localEigen (a : P.Display) (z : H a.dim) (j : ℕ) : ℝ :=
  eigenAt ((a.baseMetric g).m z) (curvatureMatrix h a z) j

theorem localEigen_fin (a : P.Display) (z : a.domain) (i : Fin a.dim) :
    localEigen g h a z i = displayEigen g h a z i := by
  rw [localEigen,eigenAt,dite_eq_left
    ⟨(a.baseMetric g).pos _ z.property,curvature_hermitian h a z,i.isLt⟩]
  rfl

theorem localEigen_change (a c : P.Display) (e : a.base ≤ c.base)
    {z : H a.dim} (hz : z ∈ a.domain) (j : ℕ) :
    localEigen g h a z j = localEigen g h c (a.coords c z) j := by
  have hw : a.coords c z ∈ c.domain := (a.substitution c e).map hz
  refine eigenAt_change g a.admitted c.admitted hz.1 (c.source (e (a.from_domain hz)))
    (curvature_hermitian h a ⟨z,hz⟩) (curvature_hermitian h c ⟨_,hw⟩) ?_ j
  rw [curvature_pp,curvature_pp,h.lineTheta_change a c e,map_smul,map_smul,
    map_smul]
  exact congrArg (Complex.I • ·) ((a.substitution c e).pullForm_apply (h.lineTheta c) hz)

theorem localEigen_compare (a c : P.Display) (ha : x ∈ a.base) (hc : x ∈ c.base) (j : ℕ) :
    localEigen g h a (a.e x) j = localEigen g h c (c.e x) j := by
  let d := a.cut c.base
  have he : x ∈ d.base := ⟨ha,hc⟩
  have H (w : P.Display) (hw : d.base ≤ w.base) :
      localEigen g h d (d.e x) j = localEigen g h w (w.e x) j := by
    rw [localEigen_change g h d w hw (d.to_domain he),Display.coords,
      Function.comp_apply,d.e.left_inv (d.source he)]
  exact (H a (a.cut_le _)).symm.trans (H c (a.cut_in _))

def eigenvalue (x : X) (i : Fin n) : ℝ :=
  let a := (P.displays_cover x).choose
  localEigen g h a (a.e x) i

theorem eigenvalue_local (a : P.Display) (hx : x ∈ a.base) (i : Fin n) :
    eigenvalue g h x i = localEigen g h a (a.e x) i :=
  localEigen_compare g h _ a (P.displays_cover x).choose_spec hx i

theorem eigenvalue_chart (a : P.Display) (z : a.domain) (i : Fin n) :
    eigenvalue g h (a.e.symm z) i =
      displayEigen g h a z (i.cast (dim_target a.admitted z.property.1 b).symm) := by
  rw [eigenvalue_local g h a (a.from_domain z.property),a.e.right_inv z.property.1,
    ← localEigen_fin]
  rfl

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
