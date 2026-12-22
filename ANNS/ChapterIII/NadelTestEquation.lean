module

public import ANNS.ChapterIII.NadelClosedField

/-! # ANNS III.2.134. The cutoff differential is closed and the difference of its primitives is closed -/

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

open LocalDolbeault WithLp DisplayProbe.ChernPart


def testField (v : Tests P p q) (x : X) : Fibre g h p q x :=
  atFibre g h p q x v

theorem weak_test (v : Tests P p q) :
    WeakDerivative g h (testField g h v) (testField g h (testD P p q v)) :=
  (weakDerivative_iff g h (represents_test g h v)
    (represents_test g h (testD P p q v))).mpr (smooth_in_domain g h v)

theorem closed_testD (v : Tests P p q) :
    WeaklyClosed g h (testField g h (testD P p q v)) := by
  apply (weaklyClosed_iff g h (represents_test g h (testD P p q v))).mpr
  apply graph_zero.mp
  have he := smooth_in_domain g h (testD P p q v)
  rwa [testD_square,map_zero] at he

theorem WeakDerivative.diff {f v : ∀ x,Fibre g h p q x} {w : ∀ x,Fibre g h p (q+1) x}
    (hf : WeakDerivative g h f w) (hv : WeakDerivative g h v w) :
    WeaklyClosed g h (fun x ↦ f x - v x) := by
  have he (t : Tests P p q) :
      tested g h (fun x ↦ f x - v x) t = tested g h f t - tested g h v t := by
    funext x
    exact inner_sub_right _ _ _
  constructor
  · intro t
    rw [he]
    exact (hf.1 t).sub (hv.1 t)
  intro t
  simp only [he,Pi.sub_apply]
  rw [integral_sub (hf.1 _) (hv.1 _),← hf.2.2 t,← hv.2.2 t,sub_self]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry