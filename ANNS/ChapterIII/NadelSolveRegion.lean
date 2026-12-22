module

public import ANNS.ChapterIII.NadelSolveChart
public import ANNS.ChapterIII.NadelTranslatedData

/-! # ANNS III.2.135. Solvability on Euclidean coordinate balls in every dimension -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral



variable {Ω Δ : Opens (H m)} {u v : H m → ℝ} {T : DistributionColumn Ω 1}


open AnalyticGeometry.Exhaustion
variable {z : H m} {ρ : ℝ} {U₀ : H m → WithBot ℝ} {F₀ : ℕ → H m → ℝ}

theorem Solvable.unshift (h : Solvable Ω (u+v)) (hv : Continuous v) : Solvable Ω u := by
  intro q t ht hf hz
  obtain ⟨v',ht',hf',he⟩ := h q t ht ((fits_shift hv).mpr hf) hz
  exact ⟨v',ht',(fits_shift hv).mp hf',he⟩

theorem solve_on_region (hz : z ∈ Ω) (hΩ : (Ω : Set _) = region z ρ)
    (hu : RepOn Ω u U₀)
    (hF : Representation.Regularizes Ω u U₀ (fun v => (OneOne.h (1:OneOne.Mat m) v v).re) F₀) :
    Solvable Ω u := by
  let : LocallyCompactSpace Ω := Ω.isOpen.locallyCompactSpace
  let y : Ω := ⟨z,hz⟩
  let D : OpenPartialHomeomorph Ω (H m) := (subchart Ω y).e
  have hd : (Atlas.domain Ω).Admits ⟨m,D⟩ := (Atlas.domain Ω).admits_chart y
  have hs : ∀ y,y ∈ D.source := mem_subchart Ω y
  have he : D.target = (Ω : Set _) := by
    ext x
    constructor
    · intro h
      have hx : D (D.symm x) ∈ (Ω : Set _) := (D.symm x).property
      rwa [D.right_inv h] at hx
    exact fun h => D.map_source (hs ⟨x,h⟩)
  apply solve_chart (euclideanMetric hd hs (domain_pure Ω)) hd hs (unitFrame _)
    (euclidean_kahler hd hs _) (coordinate_exhaustion hd hs (he.trans hΩ)) (w₀ := U₀) (F := F₀)
    _ _ he
  · rwa [he]
  · rwa [he]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
