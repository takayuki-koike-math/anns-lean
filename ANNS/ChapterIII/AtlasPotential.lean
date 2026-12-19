module

public import ANNS.ChapterIII.GluingDifferences

/-! # ANNS III.2.100. Admissibility on the original atlas, the component test and chart representatives -/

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
namespace Atlas.Potential

open Plurisubharmonic
open Plurisubharmonic.PotentialCurrent (ClosedPositive)
open AnalyticGeometry.Integration.Lelong (CoeffCurrent)

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {U V W : Opens X} {a b : Chart X} {x : X}
    {u v w : X → WithBot ℝ} {r s : X → ℝ}

structure Valid (A : Atlas X) (U : Opens X) (u : X → WithBot ℝ) : Prop where
  psh : A.PshOn u U
  dense : (U : Set X) ⊆ closure {y | u y ≠ ⊥}

theorem Valid.mono (hu : Valid A U u) (hi : V ≤ U) : Valid A V u :=
  ⟨fun y hy ↦ hu.psh y (hi hy),fun _ hy ↦ hu.dense (hi hy)⟩

theorem valid_iff (hp : A.PshOn u U) : Valid A U u ↔ NontrivialComponents U u := by
  refine ⟨?_,fun h ↦ ⟨hp,hp.dense U.isOpen h⟩⟩
  intro hu x hx
  let a := A.chart x
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp (open_coords a U.isOpen)
    _ (mem_coords (A.mem x) hx)
  obtain ⟨hy,ho,hc,ht,_⟩ := connected_window (A.mem x) Metric.isOpen_ball
    (convex_ball (a.e x) r) hs (Metric.mem_ball_self hr)
  obtain ⟨y,hz,he⟩ := _root_.mem_closure_iff.mp (hu.dense hx) _ ho hy
  exact ⟨y,hc.isPreconnected.subset_connectedComponentIn hy ht hz,he⟩

def region (a : Chart X) (U : Opens X) : Opens (H a.dim) :=
  ⟨coordsOn a U,open_coords a U.isOpen⟩

theorem region_le (a : Chart X) (hi : V ≤ U) : region a V ≤ region a U :=
  fun _ hz ↦ ⟨hz.1,hi hz.2⟩

def localCurrent (a : Chart X) (U : Opens X) (u : X → WithBot ℝ) :
    CoeffCurrent (region a U) := PotentialCurrent.current (region a U) (u ∘ a.e.symm)

theorem Valid.local (hu : Valid A U u) (ha : A.Admits a) :
    PotentialCurrent.Potential (region a U) (u ∘ a.e.symm) := by
  apply PotentialCurrent.of_dense (psh_coords ha hu.psh)
  intro z hz
  have he := (closure_coords (a.e.map_target hz.1)).mpr (hu.dense hz.2)
  rwa [a.e.right_inv hz.1] at he

theorem Valid.positive (hu : Valid A U u) (ha : A.Admits a) :
    ClosedPositive (localCurrent a U u) := (hu.local ha).positive

theorem Valid.restriction (hu : Valid A U u) (ha : A.Admits a) (hi : V ≤ U) :
    PotentialCurrent.restrict (region_le a hi) (localCurrent a U u) = localCurrent a V u :=
  PotentialCurrent.restrict_current _ (hu.local ha)

end Atlas.Potential
end ANNS.ChapterIII.ComplexGeometry
