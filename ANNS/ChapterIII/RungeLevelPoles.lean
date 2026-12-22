module

public import ANNS.ChapterIII.RungeDivisorLevels

/-! # ANNS III.2.179. Pole-controlled approximation at every real cutoff -/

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
theorem approximate_global (hd : D ≠ 0)
    {u : Ω → ℂ} (hu : ∀ x,(A.openAtlas Ω).Good u x)
    {K : Set Ω} (hk : IsCompact K) (he : 0 < ε) :
    ∃ g ∈ algebra (effectiveCartier hD) Ω,∀ x ∈ K,‖g x - u x‖ < ε := by
  let w := fun x : X => if hx : x ∈ Ω then u ⟨x,hx⟩ else 0
  have hw (x : Ω) : w x = u x := dite_eq_left x.property
  have hg : ∀ x ∈ Ω,A.Good w x := fun x hx =>
    (Atlas.good_open hw).mp (hu ⟨x,hx⟩)
  obtain ⟨g,hg',h⟩ := approximate_outside b hD hd hg hk he
  refine ⟨g,hg',fun x hx => ?_⟩
  rw [norm_sub_rev,← hw x]
  exact h x hx

include b in
theorem approximate_sublevel (hd : D ≠ 0) (hp : h.IsPositive)
    {u : Ω → ℂ} (hu : ∀ x,φ x < c → (A.openAtlas Ω).Good u x)
    {K : Set Ω} (hk : IsCompact K) (hi : ∀ x ∈ K,φ x < c) (he : 0 < ε) :
    ∃ g ∈ algebra (effectiveCartier hD) Ω,∀ x ∈ K,‖g x - u x‖ < ε := by
  obtain ⟨w,hw,hwu⟩ := approximate_level b hD hp hu hk hi (half_pos he)
  obtain ⟨g,hg,hgw⟩ := approximate_global b hD hd hw hk (half_pos he)
  refine ⟨g,hg,fun x hx => ?_⟩
  have ht := dist_triangle (g x) (w x) (u x)
  simp only [dist_eq_norm] at ht
  exact ht.trans_lt
    ((add_lt_add_of_lt_of_le (hgw x hx) (hwu x hx)).trans_eq (add_halves ε))

end ANNS.ChapterIII.CurveRunge
