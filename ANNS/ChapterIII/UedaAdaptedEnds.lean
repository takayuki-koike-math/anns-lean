module

public import ANNS.ChapterIII.UedaGluedSigns

/-! # ANNS V.4.6. The two conclusions in adapted coordinates for a finite type system -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2290000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

/-- Conclusions in adapted coordinates. Each growth statement is the
normalized equality on every window, for the same function as the sign. -/
structure AdaptedEnds (P : Patches A S J 1) (m : ℕ) where
  φ : ℝ → X → ℝ
  coefficient : ∀ a, Factors P a (φ a)
  strict : ∀ a, (m:ℝ) < a → Region P (φ a) positiveTest
  direction : ∀ a, 0 < a → a < (m:ℝ) → Region P (φ a) negativeTest

theorem PolarJets.ends [CompactSpace S] (R : PolarJets B P m) (hm : 0 < m) :
    Nonempty (AdaptedEnds P m) := by
  obtain ⟨δ,_,h⟩ := R.families hm
  exact ⟨PolarJets.family m R.s R.χ δ,fun a => (h a).1,fun a => (h a).2.1,
    fun a => (h a).2.2⟩

variable [T2Space X] [CompactSpace S] [PreconnectedSpace S]
    {ρ : J → J → X → ℂ}

/-- No jet, primitive, exceptional set, metric, or sign estimate is input. -/
theorem adapted_ends (B : IsSubmanifold A S) (hm : 0 < m) (ht : P.Unitary ρ) (ho : P.Order ρ m)
    (hn : Obstructed P ρ m) : Nonempty (AdaptedEnds P m) := by
  obtain ⟨R⟩ := curve_jets B hm ht ho hn
  exact R.ends hm

theorem positive_adapted (B : IsSubmanifold A S) (hm : 0 < m) (ht : P.Unitary ρ) (ho : P.Order ρ m)
    (hn : Obstructed P ρ m) {a : ℝ} (ha : (m:ℝ) < a) :
    ∃ φ : X → ℝ, Region P φ positiveTest ∧ Factors P a φ := by
  obtain ⟨D⟩ := adapted_ends B hm ht ho hn
  exact ⟨D.φ a,D.strict a ha,D.coefficient a⟩

theorem negative_adapted (B : IsSubmanifold A S) (hm : 0 < m) (ht : P.Unitary ρ) (ho : P.Order ρ m)
    (hn : Obstructed P ρ m) {a : ℝ} (ha : 0 < a) (hb : a < (m:ℝ)) :
    ∃ φ : X → ℝ, Region P φ negativeTest ∧ Factors P a φ := by
  obtain ⟨D⟩ := adapted_ends B hm ht ho hn
  exact ⟨D.φ a,D.direction a ha hb,D.coefficient a⟩

theorem normalized_adapted (B : IsSubmanifold A S) (hm : 0 < m) (ht : P.Unitary ρ) (ho : P.Order ρ m)
    (hn : Obstructed P ρ m) :
    ∃ φ : X → ℝ, Region P φ positiveTest ∧ Factors P (2*(m:ℝ)) φ :=
  positive_adapted B hm ht ho hn (by
    have h : 0 < (m:ℝ) := by exact_mod_cast hm
    linarith)

end ANNS.ChapterIII.UedaLevi
