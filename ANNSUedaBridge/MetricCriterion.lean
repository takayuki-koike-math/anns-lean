module

public import ANNSUedaBridge.MetricWeights
public import ANNSUedaBridge.FlatCriterion

/-! # ANNS IV.3.5–9. Metric invariance of the three equivalent conditions on the total space -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace Best.Flat
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
open UedaEstimate UedaEstimate.Cech
open ComplexGeometry Sharp
open scoped Topology
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable {a : Edges U Torus} {f : I → X → ℂ} {g : I → I → X → ℂ} {n : ℕ}
variable (B : Atlas X)
variable [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable (hu : iSup U = ⊤) (ha : Closed a)
local notation "c₀" => classOf hu a ha
local notation "d₀" => Overlap.distanceSequence B c₀
variable [Finite I] (t : Good U)

variable {w : X → ℝ} {R : ℝ} (e : Comparable w R)
include e hu ha t

theorem metric_finite (n : ℕ) : (problemWith B w a n).FiniteCost :=
  (weighted_above B e a n).finite (all_finite B hu ha t n)

theorem metric_bounds (n : ℕ) :
    (problemWith B w a n).C ≤ (R^2)^n * C B a n ∧
    C B a n ≤ (R^2)^n * (problemWith B w a n).C := by
  rw [← pow_mul,mul_comm 2 n,pow_mul]
  exact ⟨(weighted_above B e a n).constant_le (all_finite B hu ha t n),
    (weighted_below B e a n).constant_le (metric_finite B hu ha t e n)⟩

theorem metric_iff :
    Exponential (constants (problemWith B w a)) ↔ Exponential (C B a) :=
  ⟨exponential_of_le (pow_pos (zero_lt_one.trans_le e.one) 2)
      (fun n _ => (metric_bounds B hu ha t e n).2),
    exponential_of_le (pow_pos (zero_lt_one.trans_le e.one) 2)
      (fun n _ => (metric_bounds B hu ha t e n).1)⟩

end Best.Flat

open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
open Ueda Ueda.Geometry
open ANNS.ChapterIV.SmoothCurve
open scoped Manifold ContDiff
open ComplexGeometry.Atlas
variable (b : B.Pure 1)
namespace LinearModel

local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open ANNS.ChapterIV.GermCohomology
open AnalyticGerm FormalCoefficient Logarithmic AnalyticPicard
open OrderedCech.TopologicalComparison
variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [Finite P.I]
  (h : P.IsUnitaryFlat) (l : PlaneCover P)

open scoped ANNS.ChapterIV.SmoothCurve.Logarithmic
open ANNS.ChapterIV.SmoothCurve.Line.InfinitesimalLayer


open Best JetSystem
variable [ConnectedSpace X] (g : Good P.U)
variable {a : Edges P.U Torus} (p : Represents P a)

variable {w : X → ℝ} {R : ℝ}
include h l p g

/-- IV.3.6 with (289) measured pointwise in a possibly discontinuous
metric, and the analytic neighborhood topology still taken from the model. -/
theorem theorem_3_6_weighted (e : Best.Flat.Comparable w R) :
    let _ := charted P b
    let _ := manifold P b
    (@T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      Injective (rhoHat (center V))) ∧
      (Injective (rhoHat (center V)) ↔ Exponential (constants (Best.Flat.problemWith B w a))) := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨t,q⟩ := theorem_3_6 P b h l g p
  exact ⟨t,q.trans (Best.Flat.metric_iff B (cover P) p.closed g e).symm⟩

theorem theorem_3_6_continuous (d : Continuous w) (u : ∀ x,0 < w x) :
    let _ := charted P b
    let _ := manifold P b
    @T2Space (convergent (center V)).HOne (Families.natural (center V)) ↔
      Exponential (constants (Best.Flat.problemWith B w a)) := by
  let _ := charted P b
  let _ := manifold P b
  obtain ⟨R,t⟩ := Best.Flat.of_continuous d u
  obtain ⟨z,q⟩ := theorem_3_6_weighted P b h l g p t
  exact z.trans q

end LinearModel
end LinearTube
end
end ANNS.ChapterIV.JetTopology
