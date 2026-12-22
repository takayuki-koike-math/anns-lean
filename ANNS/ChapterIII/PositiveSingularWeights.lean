module

public import ANNS.ChapterIII.SingularWeightTransition
public import ANNS.ChapterIII.SingularBackground
public import ANNS.ChapterIII.AtlasCurrentData

/-! # ANNS III.2.112. Local psh representatives give the original curvature in every frame -/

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

open Bidegree.WithFrame.Connection

open MeasureTheory Plurisubharmonic
open scoped ComplexOrder ComplexConjugate

variable {L : Presentation A V 1} 
namespace SingularMetric

variable (h : L.SingularMetric) (a b : L.Display)


open Plurisubharmonic.PotentialCurrent Plurisubharmonic.Representation
open Atlas.Potential
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)
variable {U W : Opens X} {c : Chart X}
set_option backward.defeqAttrib.useBackward true

variable {u v : X → WithBot ℝ}

theorem semipositive_iff :
    h.Semipositive ↔ ∀ a : L.Display,∃ u,h.RepresentsWeight a u :=
  forall_congr' (fun a ↦ h.weight_iff a)

def pshWeight (hp : h.Semipositive) : X → WithBot ℝ :=
  ((h.semipositive_iff.mp hp) a).choose

theorem represents_weight (hp : h.Semipositive) : h.RepresentsWeight a (h.pshWeight a hp) :=
  ((h.semipositive_iff.mp hp) a).choose_spec

theorem psh_transition (hp : h.Semipositive) (ha : x ∈ a.base) (hb : x ∈ b.base) :
    h.pshWeight b hp x = h.pshWeight a hp x +
      ((-Real.log (‖a.coefficient b 0 0 x‖ ^ 2) : ℝ) : WithBot ℝ) :=
  (h.represents_weight a hp).transition h a b (h.represents_weight b hp) ha hb

theorem RepresentsWeight.current_eq (hr : h.RepresentsWeight a u) (hc : A.Admits c)
    (hu : U ≤ a.base) (hs : (U : Set X) ⊆ c.e.source) :
    h.localCurvature a c U = localCurrent c U u := by
  have ht := (hr.valid.mono hu).local hc
  refine hessian_L1_congr (h.weight_coords a hc hu hs) ht.integrable ?_
  have he := (hr.coords h a hc hu hs).ae.symm.trans ht.repr.ae
  exact he.mono (fun _ hz ↦ WithBot.coe_injective hz)

theorem psh_curvature (hp : h.Semipositive) :
    h.curvature a = localCurrent a.chart a.base (h.pshWeight a hp) :=
  (h.represents_weight a hp).current_eq h a a.admitted le_rfl (fun _ hx ↦ a.source hx)

theorem positive_current (hp : h.Semipositive) : ClosedPositive (h.curvature a) := by
  rw [h.psh_curvature a hp]
  exact (h.represents_weight a hp).valid.positive a.admitted

theorem Equivalent.psh (k : L.SingularMetric) (he : h.Equivalent k) (hp : h.Semipositive) :
    k.Semipositive := by
  apply k.semipositive_iff.mpr
  intro a
  obtain ⟨u,hu⟩ := h.semipositive_iff.mp hp a
  refine ⟨u,hu.valid,hu.ae.trans ?_⟩
  filter_upwards [he a] with z hz
  exact congrArg (fun t : ℝ ↦ (t : WithBot ℝ)) hz

end SingularMetric

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
