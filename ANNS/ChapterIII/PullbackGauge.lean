module

public import ANNS.ChapterIII.PullbackFrames
public import ANNS.ChapterIII.ChernRepresentative
public import ANNS.ChapterI.CousinPullback

/-! # ANNS III.2.22. The frame cocycle and the pulled-back transition functions -/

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

variable {B : Atlas Y} {F : Y ⟶ X} (hF : B.Regular A F)

def pullChart (y : Y) : L.Display := (L.displays_cover (F y)).choose

def aligned (y : Y) : (L.pullObject hF).data.Display :=
  L.pullDisplay hF (L.pullChart (F := F) y) y

def pullChange : CousinData.Change (L.pullObject hF).data.frameCocycle
    (L.frameCocycle.pullback F.hom) Y where
  W y := (L.aligned hF y).base
  opened y := (L.aligned hF y).base.isOpen
  cover y := ⟨y,B.mem y,(L.displays_cover (F y)).choose_spec⟩
  l := L.aligned hF
  r := L.pullChart (F := F)
  left _ := Set.Subset.rfl
  right _ := fun _ hz ↦ hz.2
  ψ _ _ := 1
  cont _ := continuousOn_const

theorem pull_gauge :
    CousinData.GaugeRelated (L.pullObject hF).data.frameCocycle
      (L.frameCocycle.pullback F.hom) := by
  refine ⟨L.pullChange hF,?_⟩
  intro u v y hu hv
  let a := L.pullChart (F := F) u
  let b := L.pullChart (F := F) v
  change 1 * (L.aligned hF u).transitionUnit (L.aligned hF v) y * 1⁻¹ =
    a.transitionUnit b (F y)
  rw [one_mul,inv_one,mul_one]
  have ha : F y ∈ a.base := hu.2
  have hb : F y ∈ b.base := hv.2
  apply Units.ext
  rw [Display.unit_value _ _ hu hv,Display.unit_value a b ha hb]
  exact L.pullDisplay_entry hF a b u v y ha hb 0 0


end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
