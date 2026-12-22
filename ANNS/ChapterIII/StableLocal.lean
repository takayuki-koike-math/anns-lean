module

public import ANNS.ChapterIII.StableLifts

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

namespace Stages.Stabilizes

open LimitGluing
attribute [local instance] enter_open
variable {b : Stages R W} 

theorem admissible_projection {ι : Type} (P : ι → Piece b.test)
    (c : LimitGluing.Covers P) : b.Admits (projection P) := by
  refine local_admits (T := total P) (b := b) (f := projection P) (LimitGluing.complex P b.start.target c) ?_
  intro x
  obtain ⟨k,y,e⟩ := LimitGluing.cover P x
  refine ⟨(P k).obj,LimitGluing.enter P k,LimitGluing.enter_open P k,?_,?_⟩
  · exact ⟨y,e⟩
  rw [LimitGluing.enter_proj]
  exact (P k).inv

end Stages.Stabilizes


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
