module

public import ANNS.ChapterIII.OhsawaDivisorComplete
public import ANNS.ChapterIII.GrauertConvexity
public import ANNS.ChapterIII.CompactDolbeaultFiniteness

/-! # ANNS III.2.196. Closed range in positive degree for an exhaustion strictly plurisubharmonic at infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}

open ANNS ANNS.ChapterII ANNS.ChapterII.Ringed
open Dolbeault AnalyticGeometry ComplexGeometry.Tangent
open FormTopology ANNS.NonnegativeCohomology
open AnalyticGeometry.CartanSerre Oka.Transfer Oka.Grauert.Serre
variable [T2Space X] [SigmaCompactSpace X]
variable {l : ℕ} {E : HolBundle.Object A l}
variable {φ : X → ℝ}

theorem StrictEnd.finite_dol (s : StrictEnd A φ) (b : A.Pure n) (E : HolBundle.Object A l)
    (p : ℕ) (h : 0 < q) : FiniteDimensional ℂ (Dol E.data p q) := by
  let := b.charted
  have := ChartedSpace.secondCountable_of_sigmaCompact (H n) X
  let Q := (valued b p E).data
  let _ := scalarModule Q.sheaf A.object.scalar q
  have : FiniteDimensional ℂ ((Underlying.D _ q).obj Q.sheaf) :=
    Bump.andreotti_grauert (example_2_31_i A.manifold) A.manifold s.convex q h Q.sheaf Q.coherent
  exact Module.Finite.equiv (sheafComparison b (omegaEncoding b p E) q).symm

theorem StrictEnd.separated (s : StrictEnd A φ) (b : A.Pure n) (E : HolBundle.Object A l)
    (C : FormTopology.Cover E.data) (p : ℕ) (h : 0 < q) : T2Space (C.topDol p q) := by
  have := s.finite_dol b E p h
  have : FiniteDimensional ℂ (C.topDol p q) := Module.Finite.equiv (C.algebraic p q).symm
  exact C.finite_hausdorff p q

end ANNS.ChapterIII.Ohsawa
