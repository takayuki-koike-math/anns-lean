module

public import ANNS.ChapterIII.EmptyModification

/-! # ANNS III.2.71. Finite composites of smooth-center blow-ups above a prescribed set. -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback

attribute [local instance] OpenLift.incl_open

variable {S L : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {I : DefiningIdeal R}

open PointBlowup

/-- Two ways to exhibit a single blow-up. A point blow-up may be supplied directly
by the atlas construction III.2.15. A general smooth closed center is specified
by the universal property of its reduced defining ideal. -/
inductive Stage : {R T : LocRingSpC} → (T ⟶ R) → Set R.space → Prop
  | point {R : LocRingSpC} (h : IsComplexManifold R) {x : R.space} {n : ℕ}
      (hp : h.chart.dimension x = n+1) : Stage (blowdown h hp) {x}
  | chart {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      {M : Atlas X} {p : X} {n : ℕ} (c : Center M p n) : Stage c.morphism {p}
  | universal {R T : LocRingSpC} {φ : T ⟶ R} {Z : Set R.space}
      (m : Over φ Z) (s : Smooth R Z) (b : BlowsUp (vanishing R Z) φ) : Stage φ Z

theorem Stage.over (a : Stage φ A) : Over φ A := by
  cases a with
  | point h hp => exact blowdown_over h hp
  | chart c => exact point_over c
  | universal m _ _ => exact m

theorem Stage.smooth (a : Stage φ A) : Smooth R A := by
  cases a with
  | point h _ => exact point_smooth (example_2_31_i h) _
  | chart c => exact point_smooth (point_over c).target _
  | universal _ s _ => exact s

/-- The count omits isomorphisms. At each stage the center lies over A. -/
inductive Steps : {R T : LocRingSpC} → (T ⟶ R) → Set R.space → ℕ → Prop
  | iso {R T : LocRingSpC} {φ : T ⟶ R} {A : Set R.space} (h : Over φ ∅) : Steps φ A 0
  | single {R T : LocRingSpC} {φ : T ⟶ R} {A Z : Set R.space}
      (b : Stage φ Z) (hz : Z ⊆ A) : Steps φ A 1
  | comp {R T S : LocRingSpC} {φ : T ⟶ R} {ψ : S ⟶ T} {A : Set R.space} {m n : ℕ}
      (f : Steps φ A m) (g : Steps ψ (φ.val.base ⁻¹' A) n) : Steps (ψ ≫ φ) A (m+n)

theorem Steps.identity (h : IsComplexSpace R) (hr : Reduced R) (A : Set R.space) :
    Steps (𝟙 R) A 0 := .iso (identity_over h hr)

theorem Steps.point (h : IsComplexManifold R) (hp : h.chart.dimension x = n+1)
    (hx : x ∈ A) : Steps (blowdown h hp) A 1 :=
  .single (.point h hp) (singleton_subset_iff.mpr hx)

theorem Steps.chart {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    {M : Atlas X} {p : X} (c : Center M p n) {Z : Set M.object.space} (hz : p ∈ Z) :
    Steps c.morphism Z 1 :=
  .single (.chart c) (singleton_subset_iff.mpr hz)

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
