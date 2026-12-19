module

public import ANNS.ChapterIII.BidegreeColumns

/-! # ANNS III.2.125. On a form of pure type, closedness is equivalent to both component equations -/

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


theorem separate_types {a d : ℕ} (hne : (p,q) ≠ (a,d)) {v y : P.MixedForm U}
    (hv : P.ofDegree p q v.val) (hy : P.ofDegree a d y.val) (e : v + y = 0) :
    v = 0 ∧ y = 0 := by
  have he : v = 0 := by
    apply Subtype.ext
    funext c i
    have H := congrArg (fun z : P.MixedForm U ↦ Bidegree.pick p q (z.val c i)) e
    change Bidegree.pick p q (v.val c i + y.val c i) = Bidegree.pick p q (0 : Local c.val.domain) at H
    rw [map_add,pick_self (hv c.val c.property i),pick_other hne (hy c.val c.property i),
      add_zero,map_zero] at H
    exact H
  exact ⟨he,(zero_add y).symm.trans (he ▸ e)⟩

theorem pure_closed_iff {v : P.MixedForm U} (hv : P.ofDegree p q v.val) :
    h.connection.D U v = 0 ↔ hol h U v = 0 ∧ anti P U v = 0 := by
  rw [mixed_decomposition,LinearMap.add_apply]
  exact ⟨separate_types (by simp) (hol_type h hv) (anti_type hv),
    fun e ↦ by rw [e.1,e.2,zero_add]⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
