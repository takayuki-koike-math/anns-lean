module

public import ANNS.ChapterIII.SmoothWeightedPair
public import ANNS.ChapterIII.ChernConnection

/-! # ANNS III.2.20. Smooth Hermitian metrics and their Chern connections exist -/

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

def Weights.metric {P : Presentation A V r} (w : P.Weights) : P.Metric where
  form := w.pair
  symm := w.symmetric
  pos := w.positive
  smooth := w.smooth_pair

/-- The smooth version of I.7.34 used before III.2.20. -/
theorem metric_exists [T2Space X] [ParacompactSpace X] : Nonempty P.Metric :=
  ⟨P.weights.some.metric⟩

theorem metric_exists_countable [T2Space X] [SecondCountableTopology X] :
    Nonempty P.Metric := by
  let := A.locallyCompact
  exact P.metric_exists

theorem chern_exists [T2Space X] [SecondCountableTopology X] :
    ∃ h : P.Metric, ∃! B : P.Connection, h.Compatible B ∧ B.HasDbar :=
  ⟨P.metric_exists_countable.some,P.metric_exists_countable.some.proposition_2_20⟩

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
