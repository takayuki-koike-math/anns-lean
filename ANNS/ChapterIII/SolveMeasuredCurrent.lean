module

public import ANNS.ChapterIII.CurrentFirstEnergy
public import ANNS.ChapterIII.TransportWeakEquation
public import ANNS.ChapterIII.RegularizedHormander
public import ANNS.ChapterIII.CompletePshMetric

/-! # ANNS III.2.113. Equation (187) for measurable coefficients, given the regularization sequence -/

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

variable {s : P.SingularMetric} {ε φ : X → ℝ} {a : ℕ → P.Metric} {δ : ℕ → X → ℝ}

def Solves187 (s : P.SingularMetric) (ε : X → ℝ) (w : ∀ x,Fibre g h n (q+1) x)
    (f : ∀ x,Fibre g h n q x) : Prop :=
  MeasurableCoefficients g h f ∧ WeakDerivative g h f w ∧
    Integrable (fieldMass g h s f) (dV g) ∧
    (∫ x,fieldMass g h s f x ∂dV g) ≤ ∫ x,fieldMass g h s w x / degreeFactor (q+1) ε x ∂dV g

theorem solve_measured (ha : Regularizes g s ε a δ)
    (hg : g.Kahler) (hφ : Fundamental.Metric.PshExhaustion A φ) (hε : ∀ x,0 < ε x)
    {w : ∀ x,Fibre g h n (q+1) x} (hw : MeasurableCoefficients g h w)
    (hc : WeaklyClosed g h w) (hm : Integrable (fieldMass g h s w) (dV g))
    (hi : Integrable (fun x ↦ fieldMass g h s w x / degreeFactor (q+1) ε x) (dV g)) :
    ∃ f,Solves187 g h s ε w f := by
  obtain ⟨u,hu,he⟩ := realize_current g h ha.increases hw hm
  have hk := (weaklyClosed_iff g (a 0) hu).mp (hc.transfer g h (a 0))
  have hd : (fun x ↦ singularMass g (a 0) s u x / degreeFactor (q+1) ε x) =ᵐ[dV g]
      (fun x ↦ fieldMass g h s w x / degreeFactor (q+1) ε x) := by
    filter_upwards [he] with x hx
    rw [hx]
  obtain ⟨v,hv,hfm,hfi⟩ := solve_regularized g ha hε hk (hm.congr he.symm)
    (hi.congr hd.symm) hg (g.complete_of_exhaustion hφ hg)
  have hy := sectionOf_rep g (a 0) v
  have hr := ((weakDerivative_iff g (a 0) hy hu).mpr hv).transfer g (a 0) h
  rw [transferField_back] at hr
  refine ⟨transferField g (a 0) h (sectionOf g (a 0) v),
    transferField_measurable g (a 0) h (hy.coefficients g (a 0)),hr,?_⟩
  rw [transferField_mass]
  exact ⟨hfm,hfi.trans_eq (integral_congr_ae hd)⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
