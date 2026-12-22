module

public import ANNS.ChapterIII.RungeRestrictionMap
public import ANNS.ChapterIII.RungeCompactExhaustion

/-! # ANNS III.2.179. Approximation by a sequence from the algebraic direct limit -/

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
theorem sublevel_sequence (hd : D ≠ 0) (hp : h.IsPositive)
    {u : Ω → ℂ} (hu : ∀ x,φ x < c → (A.openAtlas Ω).Good u x) :
    ∃ s : ℕ → Limit hD,∀ K : Set Ω,IsCompact K → (∀ x ∈ K,φ x < c) →
      TendstoUniformlyOn (fun n => (restriction hD (s n)).val) u atTop K := by
  let _ : LocallyCompactSpace Ω := (outside A D).isOpen.locallyCompactSpace
  have hc : Continuous φ :=
    continuous_iff_continuousAt.mpr fun x => ((level_strict b hD hp).1 x trivial).continuousAt
  have hs := compact_sequence (u:=u) (fun s => (restriction hD s).val)
    (isOpen_lt hc (continuous_const (y:=c))) (by
      intro K hk hi ε he
      obtain ⟨g,hg,hk'⟩ := approximate_sublevel b hD hd hp hu hk (fun _ hx => hi hx) he
      obtain ⟨t,rfl⟩ := (restriction_range hD g).mpr hg
      exact ⟨t,hk'⟩)
  obtain ⟨s,hs⟩ := hs
  exact ⟨s,fun K hk hi => hs K hk (fun _ hx => hi _ hx)⟩

include b in
theorem outside_sequence (hd : D ≠ 0) (u : A.Ring Ω) :
    ∃ s : ℕ → Limit hD,∀ K : Set Ω,IsCompact K →
      TendstoUniformlyOn (fun n => (restriction hD (s n)).val) u.val atTop K := by
  let _ : LocallyCompactSpace Ω := (outside A D).isOpen.locallyCompactSpace
  have hu (x : Ω) : (A.openAtlas Ω).Good u.val x :=
    (Atlas.good_open (fun y => Atlas.extend_eq u y)).mpr (Atlas.extend_good u x.property)
  obtain ⟨s,hs⟩ := compact_sequence (u:=u.val) (fun s => (restriction hD s).val)
    isOpen_univ (by
      intro K hk _ ε he
      obtain ⟨g,hg,hk'⟩ := approximate_global b hD hd hu hk he
      obtain ⟨t,rfl⟩ := (restriction_range hD g).mpr hg
      exact ⟨t,hk'⟩)
  exact ⟨s,fun K hk => hs K hk (subset_univ _)⟩

include b in
theorem dense_limit (hd : D ≠ 0) :
    let _ := compactOpenTopology A Ω
    DenseRange (restriction hD) := by
  intro inst u
  obtain ⟨s,hs⟩ := outside_sequence b hD hd u
  have ht : Tendsto (fun n => restriction hD (s n)) atTop (𝓝 u) := by
    have h : Topology.IsInducing (continuousSection A Ω) := ⟨rfl⟩
    apply h.tendsto_nhds_iff.mpr
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨s n,rfl⟩)

end ANNS.ChapterIII.CurveRunge
