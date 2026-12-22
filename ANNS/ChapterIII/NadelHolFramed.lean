module

public import ANNS.ChapterIII.NadelHolCurrent
public import ANNS.ChapterIII.NadelMass
public import ANNS.ChapterIII.IdealMembership

/-! # ANNS III.2.135. The multiplier ideal on the coefficients of a holomorphic section -/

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




open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame
variable {W : X → Type} [∀ y, AddCommGroup (W y)] [∀ y,Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H r) W)] {Q : Presentation A W r}
    (E : P.Encoding Q p) (d : P.Display)


variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X]
    (ha : E.adapted d)
open MeasureCoefficients


theorem ideal_on_base (s : P.SingularMetric) (v : A.Ring d.base) :
    v ∈ (s.multiplier g).onOpen d.base ↔
      ∀ z ∈ d.domain,Near MeasureTheory.volume ((fun y => (s.weight d y : EReal)) ∘ d.e.symm)
        (Atlas.extend v ∘ d.e.symm) z := by
  rw [(s.multiplier g).onOpen_iff]
  constructor
  · intro h z hz
    have hx := d.from_domain hz
    have H := (s.multiplier_germ g d hx hx v).mp (h ⟨_,hx⟩)
    have he := (near_in_chart g d.admitted (d.source hx)).mp H
    rwa [d.e.right_inv hz.1] at he
  intro h x
  apply (s.multiplier_germ g d x.property x.property v).mpr
  exact (near_in_chart g d.admitted (d.source x.property)).mpr (h _ (d.to_domain x.property))

theorem hol_framed (s : P.SingularMetric) (k : d.base ≤ U) (v : sec Q.sheaf U) :
    Framed s d p 0 ((holCurrent E U v).val ⟨d,k⟩) ↔
      ∀ i, readFunc E d ha k v i ∈ (s.multiplier g).onOpen d.base := by
  constructor
  · intro h i
    obtain ⟨F,⟨hi,hw⟩,he⟩ := h i
    rw [scalar_current] at he
    let a := formScalar E d k v i
    have hF : MeasureCoefficients.Represents d.domain MeasureTheory.volume (smoothDistr d.domain a) F :=
      ⟨hi,fun φ => (congrArg (fun f : Current d.domain => f φ) he).trans (regular_apply _ hi φ)⟩
    have hm : F =ᵐ[MeasureTheory.volume.restrict (d.domain : Set _)] a.val :=
      hF.unique ⟨coefficient_integrable a,smoothDistr_apply a⟩
    apply (ideal_on_base g d s _).mpr
    intro z hz
    exact ((hw z hz).congr_ae hz hm).congr
      ((d.domain.isOpen.eventually_mem hz).mono fun _ hy => scalar_value E d ha k v i hy)
  intro h i
  refine ⟨(formScalar E d k v i).val,⟨coefficient_integrable _,?_⟩,scalar_current E d k v i⟩
  intro z hz
  exact ((ideal_on_base g d s _).mp (h i) z hz).congr
    ((d.domain.isOpen.eventually_mem hz).mono fun _ hy => (scalar_value E d ha k v i hy).symm)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
