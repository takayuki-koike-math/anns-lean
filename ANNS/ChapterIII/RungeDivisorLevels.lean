module

public import ANNS.ChapterIII.RungeOnLevel
public import ANNS.ChapterIII.RungeAllPoles
public import ANNS.ChapterIII.OhsawaDivisorEnd

/-! # ANNS III.2.179. Strict exhaustions for the given positive metric -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.CurveRunge


open ComplexGeometry ComplexTangent TopologicalSpace Atlas
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart Y}
    {U : Opens X} {K : Set X} {f : X → ℂ} {ε : ℝ}

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed
open AnalyticGeometry Cartier Cartier.Twist LocalEquation Fractions
variable {R : LocRingSpC} {J D : Cartier.Divisor R} {W : Opens R.space}

open KodairaEmbedding Ohsawa DivisorMetric
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
variable (P : Cartier.Divisor A.object) (hP : Effective P)

open CurveIndex
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext CurveIndex.carrierCompact

variable [T2Space X] [SecondCountableTopology X] [CompactSpace X] [ConnectedSpace X]
    (b : A.Pure 1) {D : Weil.Divisor A.object} (hD : Weil.Effective D)
local notation "Ω" => outside A D

open Exhaustion Plurisubharmonic Plurisubharmonic.Strict
open HolBundle.Presentation HolBundle.Presentation.Hodge
open scoped Manifold ContDiff ComplexOrder
variable {h : (divisorLine A D).data.Metric} {c : ℝ}
local notation "φ" => divisorLevel hD h

include b in
omit [ConnectedSpace X] in
theorem level_strict (hp : h.IsPositive) :
    (A.openAtlas Ω).RealCOn ∞ φ univ ∧ (A.openAtlas Ω).StrictPshOn (Plane.ofReal φ) univ ∧ Exhausts φ := by
  let s := sizeSq (divisorSection hD) h
  have d : A.RealCOn ∞ s univ := section_size_smooth _ _
  have ds : Continuous s := continuous_iff_continuousAt.mpr fun x => (d x trivial).continuousAt
  have he : EqOn s (size _ h (divisorFrame hD)) Ω :=
    fun x hx => section_size _ h (divisor_nonzero hD) x hx
  have hpos : ∀ x ∈ Ω,0 < s x :=
    fun x hx => (he hx).symm ▸ size_pos _ h (divisorFrame hD) hx
  have sm := log_smooth b d hpos
  refine ⟨sm,fun x _ => strict_of_positive (b:=Atlas.open_pure b Ω) sm ?_,
    log_compact ds hpos (divisor_zero_size hD h)⟩
  change (Ohsawa.levi (Atlas.open_pure b Ω) (logLevel Ω s) x).PosDef
  rw [log_hessian _ h (divisorFrame hD) b he]
  exact centralCurvature_pos h hp b _

include b in
omit [ConnectedSpace X] in
theorem approximate_level (hp : h.IsPositive)
    {u : Ω → ℂ} (hu : ∀ x,φ x < c → (A.openAtlas Ω).Good u x)
    {K : Set Ω} (hk : IsCompact K) (hi : ∀ x ∈ K,φ x < c) (he : 0 < ε) :
    ∃ w : Ω → ℂ,(∀ x,(A.openAtlas Ω).Good w x) ∧ ∀ x ∈ K,‖w x - u x‖ ≤ ε := by
  obtain ⟨d,s,e⟩ := level_strict b hD hp
  exact on_level d s e hu hk hi he

end ANNS.ChapterIII.CurveRunge
