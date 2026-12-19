module

public import ANNS.ChapterIII.FibreTestSeparation
public import ANNS.ChapterIII.TestFunctionalEquality

/-! # ANNS III.2.113. Surjectivity of the L² realization on square integrable measurable fields -/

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

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

variable (P) (U : Opens X)

variable {P U}
open MeasureTheory HodgeVolume
variable {K : Set X}

variable (h : P.Metric)

open scoped InnerProductSpace
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]


set_option backward.defeqAttrib.useBackward true
open GraphCore L2Existence
open scoped LinearPMap

open DisplayProbe
set_option maxRecDepth 4096

theorem represents_iff {f : ∀ x,Fibre g h p q x} :
    (∃ u : L2Forms g h p q,Represents g h u f) ↔
      TestMeasurable g h f ∧ Integrable (fun x ↦ ‖f x‖ ^ 2) (dV g) := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨hu.test_measurable g h,(hu.square g h).1⟩
  rintro ⟨hf,hi⟩
  obtain ⟨u,hu⟩ := exists_test_match g h hf hi
  exact ⟨u,(sectionOf_rep g h u).congr g h (fibre_ae_ext g h hu)⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
