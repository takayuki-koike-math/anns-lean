module

public import ANNS.ChapterIII.BundleStar
public import ANNS.ChapterIII.FormScalarAction

/-! # ANNS III.2.105. Global fundamental form, its wedge action and the inverse star formula -/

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

def omegaForm (g : Fundamental.Metric b) (P : Presentation A V r) (U : Opens X) :
    P.BaseForm U where
  val a := Natural.up.localOp (a.val.baseMetric g) 1
  change a c ha hc e := by
    have ht := a.pull_symbol g Natural.up c e 1
    rwa [map_one] at ht

variable {P U}

theorem omega_val (a : P.Inside U) (z : a.val.domain) :
    Bidegree.evaluate a.val.domain z ((omegaForm g P U).val a) =
      ppForm singleRow ((a.val.baseMetric g).m z) := by
  change Bidegree.evaluate a.val.domain z (Natural.up.localOp _ _) = _
  rw [Natural.local_apply _ _ _ z.property,show Bidegree.evaluate a.val.domain z.val 1 =
    1 from map_one (ev z)]
  exact mul_one _

theorem wedge_eq (v : P.MixedForm U) :
    wedgeE g P U v = (omegaForm g P U).wedge v :=
  Subtype.ext (funext fun a ↦ funext fun i ↦ operator_wedge (a.val.baseMetric g) (v.val a i))

theorem lambda_eq (v : P.MixedForm U) :
    lowerE g P U v = (starIso g P U).symm ((omegaForm g P U).wedge (starIso g P U v)) := by
  rw [← wedge_eq]
  apply Subtype.ext
  funext a i
  let G := a.val.baseMetric g
  change FiberHodge.operator G smooth_lower (v.val a i) =
    FiberHodge.operator G smooth_inverse (FiberHodge.operator G smooth_lefschetz
      (FiberHodge.operator G smooth_hodge (v.val a i)))
  apply Bidegree.evaluate_ext
  intro z hz
  simp only [FiberHodge.operator_apply _ _ _ hz,lower_formula]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
