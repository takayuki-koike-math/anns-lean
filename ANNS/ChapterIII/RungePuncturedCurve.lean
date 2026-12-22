module

public import ANNS.ChapterIII.RungeSublevelSections

/-! # ANNS III.2.179. Runge approximation by meromorphic functions on a compact Riemann surface -/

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

variable (hp : h.IsPositive)
local notation "U₀" => sublevel b hD hp c

theorem meromorphic_sequence (hd : D ≠ 0) (u : (A.openAtlas Ω).Ring U₀) :
    ∃ (f : ℕ → M A.object ⊤) (g : ℕ → A.Ring Ω),
      (∀ n,PolesIn A.manifold (f n) (Weil.support D)) ∧
      (∀ n,res le_top (f n) = incl A.object Ω (g n)) ∧
      ∀ K : Set U₀,IsCompact K →
        TendstoUniformlyOn (fun n x => (g n).val x.val) u.val atTop K := by
  obtain ⟨s,hs⟩ := sublevel_sections b hD hp hd u
  exact ⟨meromorphic (effectiveCartier hD) ∘ s,restriction hD ∘ s,
    fun n => (poles_iff b hD _).mp ⟨s n,rfl⟩,fun n => (restriction_eq hD (s n)).symm,hs⟩

theorem dense_sublevel (hd : D ≠ 0) :
    let _ := compactOpenTopology (A.openAtlas Ω) U₀
    DenseRange (resLevel b hD hp (c:=c)) := by
  intro inst u
  obtain ⟨s,hs⟩ := sublevel_sections b hD hp hd u
  have ht : Tendsto (fun n => resLevel b hD hp (c:=c) (s n)) atTop (𝓝 u) := by
    have h : Topology.IsInducing (continuousSection (A.openAtlas Ω) U₀) := ⟨rfl⟩
    apply h.tendsto_nhds_iff.mpr
    exact ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr hs
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => ⟨s n,rfl⟩)

/-- ANNS III.2.179. The same sequence works for every compact subset.
The global density conclusion does not require fixing a metric. -/
theorem proposition_2_179 (hd : D ≠ 0) :
    (∀ m : (divisorLine A D).data.Metric,∀ p : m.IsPositive,∀ t : ℝ,
      ∀ u : (A.openAtlas Ω).Ring (sublevel b hD p t),
        ∃ s : ℕ → Limit hD,∀ K : Set (sublevel b hD p t),IsCompact K →
          TendstoUniformlyOn (fun n x => (restriction hD (s n)).val x.val) u.val atTop K) ∧
    (∀ f : M A.object ⊤,f ∈ range (meromorphic (effectiveCartier hD)) ↔
      PolesIn A.manifold f (Weil.support D)) ∧
    Injective (restriction hD) ∧
    (let _ := compactOpenTopology A Ω
     DenseRange (restriction hD)) :=
  ⟨fun _ p _ u => sublevel_sections b hD p hd u,poles_iff b hD,
    restriction_injective hD,dense_limit b hD hd⟩

end ANNS.ChapterIII.CurveRunge
