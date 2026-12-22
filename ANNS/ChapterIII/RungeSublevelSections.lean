module

public import ANNS.ChapterIII.RungeSequences
public import ANNS.ChapterIII.RungePoleSupport
public import ANNS.ChapterIII.RungeRestrictionMono

/-! # ANNS III.2.179. Convergence for sections on the actual open sublevel -/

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

omit [ConnectedSpace X] in
def sublevel (hp : h.IsPositive) (c : ℝ) : Opens Ω :=
  ⟨{x | φ x < c},isOpen_lt (continuous_iff_continuousAt.mpr fun x =>
    ((level_strict b hD hp).1 x trivial).continuousAt) continuous_const⟩

variable (hp : h.IsPositive)

local notation "U₀" => sublevel b hD hp c

omit [ConnectedSpace X] in
def resLevel (s : Limit hD) : (A.openAtlas Ω).Ring U₀ :=
  (A.openAtlas Ω).ofGood U₀ (restriction hD s).val (by
    intro x _
    exact (Atlas.good_open (fun y => Atlas.extend_eq (restriction hD s) y)).mpr
      (Atlas.extend_good (restriction hD s) x.property))

theorem sublevel_sections (hd : D ≠ 0) (u : (A.openAtlas Ω).Ring U₀) :
    ∃ s : ℕ → Limit hD,∀ K : Set U₀,IsCompact K →
      TendstoUniformlyOn (fun n => (resLevel b hD hp (c:=c) (s n)).val) u.val atTop K := by
  have hu (x : Ω) (hx : φ x < c) : (A.openAtlas Ω).Good (Atlas.extend u) x :=
    Atlas.extend_good u hx
  obtain ⟨s,hs⟩ := sublevel_sequence b hD hd hp hu
  refine ⟨s,fun K hk => ?_⟩
  have ht := (hs (Subtype.val '' K) (hk.image continuous_subtypeVal)
    (by rintro x ⟨y,_,rfl⟩; exact y.property)).comp (Subtype.val : U₀ → Ω)
  rw [show (Atlas.extend u) ∘ (Subtype.val : U₀ → Ω) = u.val from
    funext fun x => Atlas.extend_eq u x] at ht
  exact ht.mono (subset_preimage_image _ _)

end ANNS.ChapterIII.CurveRunge
