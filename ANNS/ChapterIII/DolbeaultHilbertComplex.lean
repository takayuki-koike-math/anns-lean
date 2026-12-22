module

public import ANNS.ChapterIII.DolbeaultHilbertContinuous

/-! # ANNS III.2.120. The smooth Dolbeault complex with its L² inclusion and its Chern formal adjoint -/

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


def dolStage : FrechetHodge.Stage where
  E := D.Global p q
  H := L2Forms g h p q
  j := inclusionL g h D p q
  injective := inclusionL_injective g h D p q
  dense := inclusionL_dense g h D p q

def formalAdjoint : D.Global p (q+1) →ₗ[ℂ] D.Global p q :=
  (globalTest D p q).symm.toLinearMap.comp
    ((testB g h p q).comp (globalTest D p (q+1)).toLinearMap)

def dolComplex : FrechetHodge.ComplexData where
  stage := dolStage g h D p
  d := D.differential p
  dSq := D.differential_sq p
  b := formalAdjoint g h D p
  adjoint q u v :=
    (dolbeaultPair g h p q).ibp (globalTest D p q u) (globalTest D p (q+1) v)

theorem box_dol (v : D.Global p q) :
    D.readForm p q (FrechetHodge.box (dolComplex g h D p) q v) =
      laplace g h ⊤ p q (D.readForm p q v) := by
  cases q with
  | zero =>
    apply P.asMixed_injective
    let u := P.asMixed ⊤ p 0 (D.readForm p 0 v)
    change _ = box g h ⊤ u
    rw [(formula_176 g h u).1,antiDag_zero g h (v := u) (D.readForm p 0 v).property.2,
      map_zero,zero_add]
    change (0 : P.MixedForm ⊤) + antiDag g h ⊤ (anti P ⊤ u) = _
    rw [zero_add]
  | succ q => rfl

def harmonic (g : Fundamental.Metric b) (h : P.Metric) (p q : ℕ) :=
  (laplace g h ⊤ p q).ker

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
