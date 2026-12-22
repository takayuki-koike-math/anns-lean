module

public import ANNS.ChapterIII.NadelChartCriterion
public import ANNS.ChapterIII.DolbeaultGrothendieckCurrents
public import ANNS.ChapterIII.MultiplierShift

/-! # ANNS III.2.135. The coordinate condition on a ball -/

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



variable {Ω Δ : Opens (H m)} {u v : H m → ℝ} {T : DistributionColumn Ω 1}


def Fits (Ω : Opens (H m)) (u : H m → ℝ) (p q : ℕ) (T : DistributionColumn Ω 1) : Prop :=
  ∀ i : Slot m 1 p q, ∃ F : H m → ℂ, LocallyIntegrableOn F Ω MeasureTheory.volume ∧
    (∀ z ∈ Ω, Near MeasureTheory.volume (fun y => (u y : EReal)) F z) ∧
    readCoeff i.2.1 i.2.2 (T i.1) = regular MeasureTheory.volume Ω F

theorem fits_chart {t : DistributionColumn d.domain 1} :
    Framed s d p q t ↔ Fits d.domain (s.weight d ∘ d.e.symm) p q t := by
  unfold Framed Fits ChartMass
  simp only [and_assoc]
  rfl

theorem Fits.ae (hT : Fits Ω u p q T)
    (he : u =ᵐ[MeasureTheory.volume.restrict (Ω : Set _)] v) :
    Fits Ω v p q T := by
  intro i
  obtain ⟨F,hF,hg,h⟩ := hT i
  refine ⟨F,hF,fun z hz => (hg z hz).of_ae hz ?_,h⟩
  filter_upwards [he] with y hy
  exact congrArg (fun t : ℝ => (t : EReal)) hy

theorem fits_shift (hv : Continuous v) :
    Fits Ω (u+v) p q T ↔ Fits Ω u p q T := by
  have H (F : H m → ℂ) (z : H m) :
      Near MeasureTheory.volume (fun y => ((u+v) y : EReal)) F z ↔
      Near MeasureTheory.volume (fun y => (u y : EReal)) F z := by
    apply shift_continuous (hv.continuousAt (x := z))
    filter_upwards with y
    exact EReal.coe_add _ _
  simp only [Fits,H]

theorem Fits.mono (hT : Fits Ω u p q T) (i : Δ ≤ Ω) :
    Fits Δ u p q (fun j => PotentialCurrent.restrict i (T j)) := by
  intro j
  obtain ⟨F,hF,hg,h⟩ := hT j
  refine ⟨F,hF.mono_set i,fun z hz => hg z (i hz),?_⟩
  rw [restrict_coeff,h,restrict_density i hF]


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
