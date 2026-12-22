module

public import ANNS.ChapterIII.StableTower

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 245000
set_option maxRecDepth 5600

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
open Modification Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings IdentityGluing
attribute [local instance] OpenLift.incl_open Square.immersion

variable {R T S G L N M : LocRingSpC}
  {i : T ⟶ R} [LocallyRingedSpace.IsOpenImmersion i.val]
  {W : Set R.space}
  {ρ : S ⟶ T} {π : G ⟶ R} {σ : L ⟶ T} {τ : N ⟶ R}

namespace Stages

variable (b : Stages R W)

/-- On every relatively compact open set, the total inverse image has
simple normal crossings at arbitrarily late finite stages. -/
def Finishes : Prop :=
  ∀ V : Opens R.space, IsCompact (closure (V : Set R.space)) → ∃ᶠ n in atTop,
    Crossings.Simple ((b.level n).restrict (preOpen (b.initial n) V))
      ((inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n).val.base ⁻¹' W)

end Stages

namespace Stages.Stabilizes

open LimitGluing
attribute [local instance] enter_open
variable {b : Stages R W} (s : b.Stabilizes)


/-- The projection to a stable finite stage restricts to an open
immersion of the window on the limit into that finite stage. -/
theorem window_open (V : Opens R.space) {n : ℕ}
    (a : b.Admits (inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n)) :
    ∃ u : s.space.restrict (preOpen s.mapTo V) ⟶
        (b.level n).restrict (preOpen (b.initial n) V),
      LocallyRingedSpace.IsOpenImmersion u.val ∧
        u ≫ inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n =
        inclusion s.space (preOpen s.mapTo V) ≫ s.mapTo := by
  let i := inclusion (b.level n) (preOpen (b.initial n) V)
  let j := inclusion s.space (preOpen s.mapTo V)
  have e : range j.val.base = (s.tail n).val.base ⁻¹' range i.val.base := by
    rw [OpenLift.incl_range, OpenLift.incl_range]
    change s.mapTo.val.base ⁻¹' (V : Set R.space) =
      (s.tail n ≫ b.initial n).val.base ⁻¹' (V : Set R.space)
    rw [s.factor]
  have ho := s.open_tail a j e
  have hs : range (j ≫ s.tail n).val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact e.le (mem_range_self _)
  obtain ⟨u,h,e'⟩ := sub_open (j ≫ s.tail n) i hs
  refine ⟨u,h,?_⟩
  change u ≫ i ≫ b.initial n = j ≫ s.mapTo
  rw [← Category.assoc,e',Category.assoc,s.factor]

theorem window_simple (h : b.Finishes) (V : Opens R.space)
    (hc : IsCompact (closure (V : Set R.space))) :
    Crossings.Simple (s.space.restrict (preOpen s.mapTo V))
      ((inclusion s.space (preOpen s.mapTo V)).val.base ⁻¹' (s.mapTo.val.base ⁻¹' W)) := by
  obtain ⟨n,hs,ha⟩ := ((h V hc).and_eventually (s.windows hc V subset_closure)).exists
  obtain ⟨u,hu,he⟩ := s.window_open V ha
  change Crossings.Simple _ ((inclusion s.space (preOpen s.mapTo V) ≫ s.mapTo).val.base ⁻¹' W)
  rw [← he]
  exact OpenRestriction.simple u hs

end Stages.Stabilizes


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
