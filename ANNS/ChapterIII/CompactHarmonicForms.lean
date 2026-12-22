module

public import ANNS.ChapterIII.DolbeaultHilbertComplex

/-! # ANNS III.2.120. The finite-dimensional kernel of (176) and its canonical injection into Dolbeault cohomology -/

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

open scoped ENNReal
set_option maxHeartbeats 2100000

open FormTopology Dolbeault
variable [CompactSpace X] (D : Cover P) (p q : ℕ)


theorem finite_complex : FrechetHodge.FiniteCohomology (dolComplex g h D p) := by
  let E : Object A r := {V := V, data := P}
  exact finiteTop b (Tangent.omegaEncoding b p E) D

theorem harmonic_eq :
    harmonic g h p q = FrechetHodge.Harmonic (dolComplex g h D p) q := by
  ext v
  change laplace g h ⊤ p q v = 0 ↔ FrechetHodge.box (dolComplex g h D p) q v = 0
  exact (congrArg (· = (0 : P.Form ⊤ p q)) (box_dol g h D p q v).symm).to_iff

omit [MeasurableSpace X] [BorelSpace X] in
theorem finite_harmonic : FiniteDimensional ℂ (harmonic g h p q) := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let D := FormTopology.canonical P
  rw [harmonic_eq g h D]
  exact FrechetHodge.harmonic_finite _ _ (finite_complex g h D p)

def harmonicIdentification : harmonic g h p q ≃ₗ[ℂ]
    FrechetHodge.Harmonic (dolComplex g h D p) q :=
  LinearEquiv.ofEq _ _ (harmonic_eq g h D p q)

omit [MeasurableSpace X] [BorelSpace X] in
theorem harmonic_closed (v : harmonic g h p q) : P.dbar ⊤ p q v.val = 0 := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  let D := FormTopology.canonical P
  exact ((FrechetHodge.is_harmonic (dolComplex g h D p) q _).mp
    (harmonicIdentification g h D p q v).property).1

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
