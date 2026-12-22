module

public import ANNS.ChapterIII.OhsawaPshCriterion

/-! # ANNS III.2.196. Compact logarithmic sublevels of the complement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2310000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
variable (L : HolBundle.Object A 1) (h : L.data.Metric) (g : Fundamental.Metric b)
open ComplexGeometry.AnalyticGeometry.Exhaustion
open Plurisubharmonic.PotentialCurrent
variable (F : L.data.Frame U) {a : ℝ} {s : X → ℝ}
open Atlas Atlas.Pure OneOne
open ANNS.ChapterIII.Ohsawa.Hartogs (inside inside_smooth levi_inside)
open Fundamental.Metric (PshExhaustion)
local notation "𝒪ₚ" b:arg U:arg => Atlas.open_pure b U

theorem compact_above [CompactSpace X] (d : Continuous s) (z : ∀ x ∉ U, s x = 0)
    (p : 0 < c) : IsCompact {x : U | c ≤ s x.val} := by
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  change IsCompact ((Subtype.val : ↥U → X) '' ((Subtype.val : ↥U → X) ⁻¹' {x | c ≤ s x}))
  rw [image_preimage_eq_of_subset]
  · exact (isClosed_le continuous_const d).isCompact
  rw [Subtype.range_coe]
  intro x hx
  by_contra m
  exact p.not_ge ((show c ≤ s x from hx).trans_eq (z x m))

def logLevel (U : Opens X) (s : X → ℝ) : U → ℝ :=
  inside U (fun x => -Real.log (s x))

theorem log_compact [CompactSpace X] [T2Space X] (d : Continuous s)
    (p : ∀ x ∈ U, 0 < s x) (z : ∀ x ∉ U, s x = 0) (t : ℝ) :
    IsCompact (closure {y : U | logLevel U s y < t}) := by
  refine (compact_above d z (Real.exp_pos (-t))).closure_of_subset ?_
  intro y hy
  change -Real.log (s y.val) < t at hy
  change Real.exp (-t) ≤ s y.val
  exact ((Real.exp_lt_exp.mpr (neg_lt.mp hy)).trans_eq (Real.exp_log (p _ y.property))).le

theorem log_smooth (b : A.Pure n) (d : A.RealCOn ∞ s univ)
    (p : ∀ x ∈ U, 0 < s x) :
    (A.openAtlas U).RealCOn ∞ (logLevel U s) univ := by
  apply inside_smooth b
  intro x hx
  apply (Atlas.realC_iff (b.admitted x) (b.mem x)).mpr
  have r := (Atlas.realC_iff (b.admitted x) (b.mem x)).mp (d x trivial)
  have w : (s ∘ (b.coord x).symm) (b.coord x x) ≠ 0 := by
    rw [Function.comp_apply,(b.coord x).left_inv (b.mem x)]
    exact (p x hx).ne'
  exact (r.log w).neg

end ANNS.ChapterIII.Ohsawa

