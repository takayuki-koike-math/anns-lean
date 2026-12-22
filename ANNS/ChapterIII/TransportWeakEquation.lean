module

public import ANNS.ChapterIII.LineCurrentChange

/-! # ANNS III.2.113. Distributional closedness and the weak equation do not depend on the reference metric -/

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

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {f : ∀ x,Fibre g h p q x} {w : ∀ x,Fibre g h p (q+1) x}

theorem Testable.transfer (hf : Testable g h f) : Testable g k (transferField g h k f) := by
  intro v
  rw [← ratio_test_back g k h v,transferField_tested]
  exact hf _

theorem WeaklyClosed.transfer (hf : WeaklyClosed g h f) :
    WeaklyClosed g k (transferField g h k f) := by
  refine ⟨hf.1.transfer g h k,fun v ↦ ?_⟩
  rw [← ratio_test_back g k h v,ratio_testB,transferField_tested]
  exact hf.2 _

theorem WeakDerivative.transfer (hw : WeakDerivative g h f w) :
    WeakDerivative g k (transferField g h k f) (transferField g h k w) := by
  refine ⟨hw.1.transfer g h k,hw.2.1.transfer g h k,fun v ↦ ?_⟩
  rw [← ratio_test_back g k h v,ratio_testB,transferField_tested,transferField_tested]
  exact hw.2.2 _

theorem transferField_closed :
    WeaklyClosed g k (transferField g h k f) ↔ WeaklyClosed g h f := by
  refine ⟨fun hv ↦ ?_,fun hv ↦ hv.transfer g h k⟩
  simpa only [transferField_back] using hv.transfer g k h

theorem transferField_weak :
    WeakDerivative g k (transferField g h k f) (transferField g h k w) ↔
      WeakDerivative g h f w := by
  refine ⟨fun hv ↦ ?_,fun hv ↦ hv.transfer g h k⟩
  simpa only [transferField_back] using hv.transfer g k h

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
