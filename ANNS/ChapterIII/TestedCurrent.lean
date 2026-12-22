module

public import ANNS.ChapterIII.MeasurableFibreSection
public import ANNS.ChapterIII.DistributionalDolbeault
public import ANNS.ChapterIII.LeastNormSolution

/-! # ANNS III.2.113. Weak equations of forms in terms of their measurable coefficients -/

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

/-- Density of a current against a compactly supported smooth test, with the
pairing linear in the current. -/
def tested (f : ∀ x,Fibre g h p q x) (v : Tests P p q) (x : X) : ℂ :=
  ⟪atFibre g h p q x v,f x⟫_ℂ

def Testable (f : ∀ x,Fibre g h p q x) : Prop :=
  ∀ v : Tests P p q, Integrable (tested g h f v) (dV g)

def WeakDerivative (f : ∀ x,Fibre g h p q x) (w : ∀ x,Fibre g h p (q+1) x) : Prop :=
  Testable g h f ∧ Testable g h w ∧
    ∀ v : Tests P p (q+1),(∫ x,tested g h w v x ∂dV g) =
      ∫ x,tested g h f (testB g h p q v) x ∂dV g

def WeaklyClosed (f : ∀ x,Fibre g h p q x) : Prop :=
  Testable g h f ∧ ∀ v : Tests P p (q+1),
    (∫ x,tested g h f (testB g h p q v) x ∂dV g) = 0

variable {f : ∀ x,Fibre g h p q x} {w : ∀ x,Fibre g h p (q+1) x}
    {u : L2Forms g h p q} {y : L2Forms g h p (q+1)}
    (hu : Represents g h u f) (hy : Represents g h y w)

include hu in
theorem Represents.testable : Testable g h f :=
  fun v ↦ (Represents.pair g h (represents_test g h v) hu).1

include hu in
theorem Represents.tested_integral (v : Tests P p q) :
    (∫ x,tested g h f v x ∂dV g) = ⟪embed g h p q v,u⟫_ℂ :=
  (Represents.pair g h (represents_test g h v) hu).2

include hu hy in
theorem weakDerivative_iff : WeakDerivative g h f w ↔ (u,y) ∈ (dolbeault g h p q).graph := by
  rw [WeakDerivative,weak_iff]
  simp only [hu.testable g h,hy.testable g h,true_and,hu.tested_integral g h,hy.tested_integral g h]

include hu in
theorem weaklyClosed_iff : WeaklyClosed g h f ↔ u ∈ (dolbeault g h p q).ker := by
  rw [WeaklyClosed,← graph_zero,weak_iff]
  simp only [hu.testable g h,true_and,hu.tested_integral g h,inner_zero_right,eq_comm]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
