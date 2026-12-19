module

public import ANNS.ChapterIII.LocalCurrentCoefficients
public import ANNS.ChapterIII.SingularHormanderTheorem

/-! # ANNS III.2.113. Local square integrability and testing follow from the singular norm hypothesis -/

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

open DisplayProbe

variable {s : P.SingularMetric} {a : ℕ → P.Metric} (ha : IncreasesTo g a s)
    {f : ∀ x,Fibre g h p q x} (hf : MeasurableCoefficients g h f)
    (hm : Integrable (fieldMass g h s f) (dV g))

structure RegularCoefficients (f : ∀ x,Fibre g h p q x) : Prop where
  testable : Testable g h f
  localL2 : ∀ d : P.Inside ⊤,∀ i : Slot d.val.dim 1 p q,∀ S : Set (H d.val.dim),
    IsCompact S → S ⊆ d.val.domain → MemLp (fieldCoeff g h d f i) 2 (MeasureTheory.volume.restrict S)
  localL1 : ∀ d : P.Inside ⊤,∀ i : Slot d.val.dim 1 p q,
    LocallyIntegrableOn (fieldCoeff g h d f i) d.val.domain MeasureTheory.volume

include ha hf hm in
theorem regular_coefficients : RegularCoefficients g h f := by
  obtain ⟨u,hu,_⟩ := realize_current g h ha hf hm
  constructor
  · simpa only [transferField_back] using (hu.testable g (a 0)).transfer g (a 0) h
  · intro d i S hs he
    rw [← transferField_coeff g h (a 0)]
    exact hu.coefficient_L2 g (a 0) d i hs he
  · intro d i
    rw [← transferField_coeff g h (a 0)]
    exact hu.coefficient_L1 g (a 0) d i

omit [T2Space X] in
theorem RegularCoefficients.apply (hc : RegularCoefficients g h f)
    (d : P.Inside ⊤) (i : Slot d.val.dim 1 p q) (ψ : Test d.val.domain) :
    coeffDistribution g h d f i ψ = ∫ z,fieldCoeff g h d f i z * ψ z :=
  regular_apply MeasureTheory.volume (hc.localL1 d i) ψ

theorem equation_187 {φ ε : X → ℝ} (hg : g.Kahler)
    (hφ : Fundamental.Metric.PshExhaustion A φ) (hc : Continuous ε)
    (hp : ∀ x,0 < ε x) (hs : SingularLower g s ε) (reg : RegularizationInput g s ε)
    {w : ∀ x,Fibre g h n (q+1) x} (hw : MeasurableCoefficients g h w)
    (hz : ∀ v : Tests P n (q+1+1),(∫ x,tested g h w (testB g h n (q+1) v) x ∂dV g) = 0)
    (hm : Integrable (fieldMass g h s w) (dV g))
    (hi : Integrable (fun x ↦ fieldMass g h s w x / degreeFactor (q+1) ε x) (dV g)) :
    RegularCoefficients g h w ∧ ∃ f,RegularCoefficients g h f ∧ Solves187 g h s ε w f := by
  obtain ⟨a,δ,ha⟩ := reg hg ⟨φ,hφ⟩ hc hp hs
  have hr := regular_coefficients g h ha.increases hw hm
  obtain ⟨y,hy⟩ := solve_measured g h ha hg hφ hp hw ⟨hr.testable,hz⟩ hm hi
  exact ⟨hr,y,regular_coefficients g h ha.increases hy.1 hy.2.2.1,hy⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
