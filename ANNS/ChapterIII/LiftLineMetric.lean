module

public import ANNS.ChapterIII.LiftLineDisplay

/-! # ANNS III.2.119. Restriction of a smooth Hermitian line metric through every local homeomorphism -/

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

set_option maxRecDepth 4096
set_option maxHeartbeats 420000
open Fundamental

namespace LocalIsomorphism
variable {F : Y → X} (u : IsLocalHomeomorph F)


def lengthData : Metric.NormData (P.pullObject (Lift.projection A u)).data Y where
  chart := lifted P u
  value y := h.lengthSq (original P F y) ∘ F
  cover y := ⟨y,lifted_mem u P y⟩
  pos y _ ht := h.lengthSq_pos _ (lifted_source u y ht)
  smooth y := by
    intro z hz
    have hc := (h.smooth_lengthSq (original P F y)).contDiffAt
      ((original P F y).domain.isOpen.mem_nhds (lifted_domain u y hz))
    exact (hc.congr_of_eventuallyEq ((lifted_near u y hz).fun_comp (h.lengthSq (original P F y)))).contDiffWithinAt
  change y t z hy ht := by
    rw [lifted,lifted,P.pullDisplay_entry (Lift.projection A u) (original P F y) (original P F t) y t z (lifted_source u y hy)
      (lifted_source u t ht)]
    exact h.lengthSq_change _ _ (lifted_source u y hy)

def metric : (P.pullObject (Lift.projection A u)).data.Metric := (lengthData h u).metric

theorem length (y : Y) {t : Y} (ht : t ∈ (lifted P u y).base) :
    (metric h u).lengthSq (lifted P u y) t = h.lengthSq (original P F y) (F t) :=
  (lengthData h u).length y ht

theorem weight (y : Y) {z : H (lifted P u y).dim} (hz : z ∈ (lifted P u y).domain) :
    (metric h u).weight (lifted P u y) ∘ (lifted P u y).e.symm =ᶠ[𝓝 z]
      h.weight (original P F y) ∘ (original P F y).e.symm := by
  filter_upwards [(lifted P u y).domain.isOpen.mem_nhds hz,lifted_near u y hz] with w hw he
  simp only [Function.comp_apply,Metric.weight,length h u y ((lifted P u y).from_domain hw),
    show F ((lifted P u y).e.symm w) = _ from he]

end LocalIsomorphism

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
