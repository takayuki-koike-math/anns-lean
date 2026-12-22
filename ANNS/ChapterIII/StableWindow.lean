module

public import ANNS.ChapterIII.StableSupport

/-! # ANNS III.2.72. Constructing a modification from stabilizing stages -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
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

/-- A witness available on one open region of the base. -/
structure Window (b : Stages R W) where
  region : Opens R.space
  n : ℕ
  ready : b.Admits (inclusion (b.level n) (preOpen (b.initial n) region) ≫ b.initial n)

variable {b : Stages R W}

namespace Window

variable (p : Window b)

abbrev chart := (b.level p.n).restrict (preOpen (b.initial p.n) p.region)
abbrev incl : p.chart ⟶ b.level p.n :=
  inclusion (b.level p.n) (preOpen (b.initial p.n) p.region)
abbrev mapTo : p.chart ⟶ R := p.incl ≫ b.initial p.n

theorem lift {T : LocRingSpC} (f : T ⟶ R) (h : IsComplexSpace T) (a : b.Admits f)
    (hf : ∀ x, f.val.base x ∈ p.region) : ∃! g : T ⟶ p.chart, g ≫ p.mapTo = f := by
  obtain ⟨v,e⟩ := a.2.2 p.n
  have sub : range v.val.base ⊆ range p.incl.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    change (v ≫ b.initial p.n).val.base x ∈ p.region
    rw [e]
    exact hf x
  refine ⟨OpenLift.factor p.incl v sub,?_,?_⟩
  · change OpenLift.factor p.incl v sub ≫ p.incl ≫ b.initial p.n = f
    rw [← Category.assoc,OpenLift.factor_comp,e]
  intro w hw
  have := OpenLift.mono p.incl
  apply (cancel_mono p.incl).mp
  rw [OpenLift.factor_comp]
  exact a.unique h ((Category.assoc _ _ _).trans hw) e

def piece : LimitGluing.Piece b.test where
  region := p.region
  obj := p.chart
  proj := p.mapTo
  complex := space_out p.incl (b.initial_over p.n).source
  inside x := x.property
  inv := p.ready
  universal := p.lift

theorem proper : p.piece.Proper := by
  intro K sub hk
  have h := b.initial_over p.n
  let H := (b.initial p.n).val.base ⁻¹' K
  have hc : IsCompact H := h.proper.isCompact_preimage hk
  have m : H ⊆ range p.incl.val.base := by
    rw [OpenLift.incl_range]
    exact preimage_mono sub
  change IsCompact (p.incl.val.base ⁻¹' H)
  rw [(embedding p.incl).toIsEmbedding.isCompact_iff,image_preimage_eq_of_subset m]
  exact hc

end Window

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
