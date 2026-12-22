module

public import ANNS.ChapterIII.NadelChartAlgebra
public import ANNS.ChapterIII.DolbeaultWeights

/-! # ANNS III.2.135. Scalar currents with weighted densities -/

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

open DisplayProbe
open LocalDolbeault Positivity TensorProduct




open scoped ENNReal


open _root_.ANNS.ChapterIII.ComplexGeometry.Multiplier
variable {C D : X → ℂ} {d : P.Display}


open Plurisubharmonic.PotentialCurrent LocalDolbeault.Patching
open AnalyticGeometry.Integration.Restriction


open WeightedIntegral
variable {G F : H d.dim → ℂ}


def allowed (s : P.SingularMetric) (d : P.Display) : Submodule ℂ (Current d.domain) where
  carrier := {T | ∃ F,ChartMass s d F ∧ MeasureCoefficients.Represents d.domain
    MeasureTheory.volume (⇑T) F}
  add_mem' := by
    rintro _ _ ⟨F,hF,h₁⟩ ⟨G,hG,h₂⟩
    exact ⟨F+G,hF.add hG,h₁.add h₂⟩
  zero_mem' := ⟨0,ChartMass.zero s d,MeasureCoefficients.Represents.zero _ _⟩
  smul_mem' := by
    rintro t _ ⟨F,hF,h₁⟩
    exact ⟨t • F,hF.smul t,h₁.smul t⟩

theorem allowed_iff {T : Current d.domain} : T ∈ allowed s d ↔
    ∃ F, ChartMass s d F ∧ T = regular MeasureTheory.volume d.domain F := by
  constructor
  · rintro ⟨F,hF,h₁⟩
    refine ⟨F,hF,ContinuousLinearMap.ext fun ψ => ?_⟩
    exact (h₁.test ψ).trans (regular_apply _ hF.1 ψ).symm
  rintro ⟨F,hF,rfl⟩
  exact ⟨F,hF,hF.1,regular_apply _ hF.1⟩

theorem allowed_scale {T : Current d.domain} (ht : T ∈ allowed s d) (a : Scalar d.domain) :
    scaleDistr a T ∈ allowed s d := by
  obtain ⟨F,hF,h₁⟩ := ht
  refine ⟨F*a.val,hF.mul a.property.1.continuousOn,hF.1.mul_continuousOn
    a.property.1.continuousOn d.domain.isOpen.isLocallyClosed,?_⟩
  intro ψ
  change T (scaleTest a ψ) = _
  rw [h₁.test]
  simp only [scaleTest_apply,Pi.mul_apply,mul_assoc]

theorem framed_iff {t : DistributionColumn d.domain 1} :
    Framed s d p q t ↔ ∀ i : Slot d.dim 1 p q,
      readCoeff i.2.1 i.2.2 (t i.1) ∈ allowed s d :=
  forall_congr' fun _ => allowed_iff.symm

theorem scale_read {Ω : Opens (H m)} (a : Scalar Ω) (J : Index p m) (K : Index q m)
    (T : Field (Current Ω) m) :
    readCoeff J K (currentField a T) = scaleDistr a (readCoeff J K T) := by
  induction T using TensorProduct.inductionOn with
  | tmul t v =>
    simp only [currentField,TensorProduct.map_tmul,LinearMap.id_apply,readCoeff_apply,map_smul]
  | add _ _ h k => rw [map_add,map_add,map_add,map_add,h,k]

theorem framed_scale {t : DistributionColumn d.domain 1} (ht : Framed s d p q t)
    (a : Scalar d.domain) : Framed s d p q (fun j => currentField a (t j)) := by
  apply framed_iff.mpr
  intro i
  rw [scale_read]
  exact allowed_scale (framed_iff.mp ht i) a


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
