module

public import ANNS.ChapterIII.TwistedDeRhamTheorem
public import ANNS.ChapterIII.SmoothFieldEquiv
public import ANNS.ChapterIII.ClosedScalars

/-! # ANNS III.2.126. Flatness as local constancy in the given unitary frames on the original bundle -/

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

def LocallyParallel (f : ∀ y : U, V y.val) : Prop :=
  ∀ (a : P.Display) (i : P.I) (ha : (adapted a i).base ≤ U),
    ∀ j : Fin r, ∃ t : Scalar (adapted a i).domain,
      (∀ x (hx : x ∈ (adapted a i).base),
        t.val (a.e x) = P.read i x (f ⟨x,ha hx⟩) j) ∧
      ∀ z ∈ (adapted a i).domain, ∀ᶠ w in 𝓝 z, t.val w = t.val z

theorem value_in_frame {v : P.Form U 0 0} {f : ∀ y : U, V y.val}
    (hv : P.Represents f v) (a : P.Display) (i : P.I) (ha : (adapted a i).base ≤ U)
    (j : Fin r) {t : Scalar (adapted a i).domain}
    (ht : Connection.scalar (adapted a i).domain t = v.val ⟨adapted a i,ha⟩ j)
    (hx : x ∈ (adapted a i).base) :
    t.val (a.e x) = P.read i x (f ⟨x,ha hx⟩) j := by
  let c := adapted a i
  have e := hv c x hx (ha hx) j
  rw [Form.point_eq _ c ha hx,Display.atPoint,← ht,scalar_eval] at e
  apply (Function.LeftInverse.injective (constant_unit c.dim))
  exact e.trans (congrArg (fun z : H r ↦ unitForm c.dim (z j))
    (P.read_localFrame (i := i) hx.2 _))

theorem parallel_of_closed {v : P.Form U 0 0} {f : ∀ y : U, V y.val}
    (hv : P.Represents f v)
    (hc : u.metric.connection.D U (P.asMixed U 0 0 v) = 0) :
    LocallyParallel (P := P) f := by
  intro a i ha j
  let c : P.Inside U := ⟨adapted a i,ha⟩
  obtain ⟨t,ht⟩ := zero_form.mp (v.property.2 c.val c.property j)
  refine ⟨t,fun _ hx ↦ value_in_frame hv a i ha j ht hx,fun _ hz ↦ closed_scalar_local t ?_ hz⟩
  have e := D_column u.metric (a := c) (u.identity_matrix a i) (P.asMixed U 0 0 v) j
  rw [hc] at e
  rw [ht]
  exact e.symm

end DeRham

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
