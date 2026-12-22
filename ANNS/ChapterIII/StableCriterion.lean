module

public import ANNS.ChapterIII.StableControl
public import ANNS.ChapterIII.StableFinish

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

/-- One witness for a compact set. The finite stage has simple total
transform above an open neighbourhood of the set. A single analytic
set off the neighbourhood controls all later centres. -/
def DoneOn (K : Set R.space) : Prop :=
  ∃ (V : Opens R.space), K ⊆ (V : Set R.space) ∧ ∃ n,
    ∃ B ⊆ (b.initial n).val.base ⁻¹' (W \ (V : Set R.space)),
      AnalyticSubset (b.level n) B ∧ b.Controls n B ∧
      Crossings.Simple ((b.level n).restrict (preOpen (b.initial n) V))
        ((inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n).val.base ⁻¹' W)

def Exhausts : Prop := ∀ K : Set R.space, IsCompact K → b.DoneOn K

variable {b}

theorem DoneOn.mono {K L : Set R.space} (a : b.DoneOn K) (e : L ⊆ K) : b.DoneOn L := by
  obtain ⟨V,hv,t⟩ := a
  exact ⟨V,e.trans hv,t⟩

theorem Exhausts.stabilizes (a : b.Exhausts) : b.Stabilizes := by
  apply b.stabilizes_of_one_stage
  intro K hk
  obtain ⟨V,hv,n,B,hs,ha,c,_⟩ := a K hk
  exact ⟨n,B,fun x hx => ⟨(hs hx).1,fun h => (hs hx).2 (hv h)⟩,ha,c⟩

theorem Exhausts.finishes (a : b.Exhausts) : b.Finishes := by
  intro U hu
  obtain ⟨V,hv,n,B,hs,ha,c,h⟩ := a _ hu
  have hd : Dense Bᶜ := by
    apply (b.initial_over n).dense.mono
    intro p hp hb
    exact hp (hs hb).1
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop n] with m hm
  let i := inclusion (b.level n) (preOpen (b.initial n) V)
  let j := inclusion (b.level m) (preOpen (b.initial m) U)
  let p := b.between n m hm
  have e : (j ≫ p) ≫ b.initial n = j ≫ b.initial m := by
    rw [Category.assoc,b.between_initial hm]
  have hv' (x) : (b.initial n).val.base ((j ≫ p).val.base x) ∈ V := by
    change ((j ≫ p) ≫ b.initial n).val.base x ∈ V
    rw [e]
    exact hv (subset_closure x.property)
  have ho := (c.over ha hd hm).away.test j fun x hx => (hs hx).2 (hv' x)
  have sub : range (j ≫ p).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    exact range_subset_iff.mpr hv'
  obtain ⟨u,hu,eq⟩ := sub_open (j ≫ p) i sub
  have hu' : u ≫ i ≫ b.initial n = j ≫ b.initial m := by
    rw [← Category.assoc,eq,e]
  change Crossings.Simple _ ((j ≫ b.initial m).val.base ⁻¹' W)
  rw [← hu']
  exact OpenRestriction.simple u h

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
