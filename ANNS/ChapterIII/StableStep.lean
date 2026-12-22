module

public import ANNS.ChapterIII.StableImages
public import ANNS.ChapterIII.StableSingular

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

/-- Local witness on a compact subset of the singular set. The
conditions involve a single finite stage and the subsequent individual
edges. No maps from an infinite limit are part of the data. -/
def SettlesOn (b : Stages R W) (K : Set R.space) : Prop :=
  ∃ (V : Opens R.space), K ⊆ (V : Set R.space) ∧ ∃ n,
    Crossings.Simple ((b.level n).restrict (preOpen (b.initial n) V))
      ((inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n).val.base ⁻¹' W) ∧
    ∀ m ≥ n, ∃ Z ⊆ (b.initial m).val.base ⁻¹' (W \ (V : Set R.space)), Over (b.edge m) Z

variable {b : Stages R W}

theorem DoneOn.settles {K : Set R.space} (a : b.DoneOn K) : b.SettlesOn K := by
  obtain ⟨V,hv,n,B,hs,_,c,t⟩ := a
  refine ⟨V,hv,n,t,?_⟩
  intro m hm
  obtain ⟨Z,hz,h⟩ := c.edge hm
  refine ⟨Z,?_,hz⟩
  rw [← b.between_initial hm]
  exact fun x hx => hs (h hx)

/-- The local witnesses imply escape of the exceptional sets of the edges. -/
theorem escapes_of_settles (a : ∀ K : Set R.space, K ⊆ W → IsCompact K → b.SettlesOn K) :
    b.Escapes := by
  intro K hk
  obtain ⟨V,hv,n,_,g⟩ := a (K ∩ W) inter_subset_right (hk.inter_right (analytic_closed b.analytic))
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨Z,hs,hz⟩ := g m hm
  exact ⟨Z,fun x hx => ⟨(hs hx).1,fun hp => (hs hx).2 (hv ⟨hp,(hs hx).1⟩)⟩,hz⟩

end Stages

theorem resolved_iff_escape :
    Parallel.Resolved R ↔ ∃ b : Stages R (singular R), b.Escapes ∧ b.Finishes := by
  rw [resolved_iff_stages]
  exact exists_congr fun b => and_congr b.escapes_iff_stabilizes.symm Iff.rfl


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
