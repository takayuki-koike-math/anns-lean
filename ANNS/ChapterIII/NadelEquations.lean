module

public import ANNS.ChapterIII.NadelGraphComparison

/-! # ANNS III.2.135. Weak and distributional Dolbeault equations for locally integrable mass -/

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

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {f' : ∀ x,Fibre g h p (q+1) x}

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem coeff_zero (d : P.Inside ⊤) (i : Slot d.val.dim 1 p q) :
    fieldCoeff g h d 0 i = 0 := by
  funext z
  simp [fieldCoeff]

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem measurable_zero (p q : ℕ) :
    MeasurableCoefficients g h (0 : ∀ x,Fibre g h p q x) := by
  intro d i
  rw [coeff_zero]
  exact aemeasurable_const

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem describes_zero (U : Opens X) (p q : ℕ) :
    Describes g h (0 : P.CurrentForm U p q) 0 := by
  intro d hd i
  change readCoeff i.2.1 i.2.2 (0 : Field (Current d.domain) d.dim) = _
  rw [map_zero,coeffDistribution,coeff_zero]
  apply ContinuousLinearMap.ext
  intro ψ
  rw [regular_apply _ (show LocallyIntegrableOn (0 : H d.dim → ℂ) d.domain MeasureTheory.volume from locallyIntegrableOn_zero) ψ]
  simp

omit [T2Space X] in
theorem mass_zero (s : P.SingularMetric) (p q : ℕ) :
    LocallyIntegrable (fieldMass g h s (0 : ∀ x,Fibre g h p q x)) (dV g) := by
  rw [show fieldMass g h s (0 : ∀ x,Fibre g h p q x) = (fun _ => 0) by
    funext x; simp [fieldMass]]
  exact locallyIntegrable_zero

variable (hφ : Fundamental.Metric.PshExhaustion A φ) (ha : IncreasesTo g a s)
    (hf : MeasurableCoefficients g h f) (hf' : MeasurableCoefficients g h f')
    (hm : LocallyIntegrable (fieldMass g h s f) (dV g))
    (hm' : LocallyIntegrable (fieldMass g h s f') (dV g))
    {T : P.CurrentForm ⊤ p q} {T' : P.CurrentForm ⊤ p (q+1)}

include hφ ha hf hm

include hf' hm' in
theorem weak_iff_current (hv : Describes g h T f) (hw : Describes g h T' f') :
    WeakDerivative g h f f' ↔ P.currentDbar ⊤ p q T = T' := by
  obtain ⟨k,u,y,hu,hy⟩ := realize_pair g h hφ ha hf hf' hm hm'
  rw [describes_ext g h hv (describes_rep g h k hu),describes_ext g h hw (describes_rep g h k hy),
    ← graph_iff,← weakDerivative_iff g k hu hy,transferField_weak]

theorem closed_iff_current (hv : Describes g h T f) :
    WeaklyClosed g h f ↔ P.currentDbar ⊤ p q T = 0 := by
  rw [← weak_iff_current g h hφ ha hf (measurable_zero g h p (q+1)) hm
      (mass_zero g h s p (q+1)) hv (describes_zero g h ⊤ p (q+1))]
  have h0 : Testable g h (0 : ∀ x,Fibre g h p (q+1) x) := by
    intro v
    rw [show tested g h (0 : ∀ x,Fibre g h p (q+1) x) v = (fun _ => 0) by
      funext x; simp [tested]]
    exact integrable_zero _ _ _
  simp only [WeakDerivative,WeaklyClosed,h0,true_and,tested,Pi.zero_apply,
    inner_zero_right,integral_zero,eq_comm]

theorem local_realization :
    ∃ T : P.CurrentForm ⊤ p q, Describes g h T f := by
  obtain ⟨k,u,y,hu,_⟩ := realize_pair g h hφ ha hf (measurable_zero g h p (q+1)) hm
    (mass_zero g h s p (q+1))
  exact ⟨_,describes_rep g h k hu⟩


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
