module

public import ANNS.ChapterIII.LogarithmCover

/-! # ANNS III.2.22. From a continuous Čech lift to holomorphic logarithms fⱼₖ -/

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

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (L : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext

namespace LogCover

variable {L} (C : L.LogCover)

abbrev chart (i : C.I) : L.Display := C.refine.index i

theorem subordinate (i : C.I) : C.W i ≤ (C.chart i).base := C.refine.le i

abbrev pair (t : Fin 2 → C.I) : Opens X := meet C.W t

def value (t : Fin 2 → C.I) (x : X) : ℂ :=
  if h : x ∈ C.pair t then (C.logs t).val ⟨x,h⟩ else 0

theorem value_eq (t : Fin 2 → C.I) (x : C.pair t) :
    C.value t x = (C.logs t).val x := dite_eq_left x.property

theorem continuous (t : Fin 2 → C.I) : ContinuousOn (C.value t) (C.pair t : Set X) := by
  rw [continuousOn_iff_continuous_domRestrict,
    show Set.domRestrict (C.pair t : Set X) (C.value t) = (C.logs t).val from
      funext (C.value_eq t)]
  exact (C.logs t).property

theorem lift_value (t : Fin 2 → C.I) (x : X) (hx : x ∈ C.pair t) :
    (C.chart (t 0)).coefficient (C.chart (t 1)) 0 0 x =
      Complex.exp (period * C.value t x) := by
  have ha := C.subordinate (t 0) (hx 0)
  have hb := C.subordinate (t 1) (hx 1)
  let y : C.pair t := ⟨x,hx⟩
  have he := congrArg (fun z : (continuousValues X (Additive ℂˣ)).group (C.pair t) ↦
    (z.val y).toMul.val) (congrFun C.lift_exp t)
  rw [← Display.unit_value _ _ ha hb,C.value_eq t y,mul_comm]
  exact he.symm

theorem holomorphic (t : Fin 2 → C.I) : L.GoodOn (C.pair t) (C.value t) := by
  intro x hx
  apply regular_lift ((C.continuous t).continuousAt ((C.pair t).isOpen.mem_nhds hx))
    ((C.chart (t 0)).coefficient_good (C.chart (t 1)) 0 0
      (C.subordinate _ (hx 0)) (C.subordinate _ (hx 1)))
  exact ((C.pair t).isOpen.eventually_mem hx).mono fun z hz ↦ C.lift_value t z hz

end LogCover


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
