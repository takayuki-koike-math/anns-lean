module

public import ANNS.ChapterIII.StableWindow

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

variable {b : Stages R W}

theorem Stabilizes.windows (s : b.Stabilizes)
    {K : Set R.space} (hk : IsCompact K) (V : Opens R.space) (sub : (V : Set R.space) ⊆ K) :
    ∀ᶠ n in atTop, b.Admits (inclusion (b.level n) (preOpen (b.initial n) V) ≫ b.initial n) := by
  filter_upwards [s K hk] with n hn
  obtain ⟨B,i,a⟩ := hn
  exact a.admits _ fun p hp => (i hp).2 (sub p.property)

theorem Stabilizes.around (s : b.Stabilizes) (x : R.space) :
    ∃ p : Window b, x ∈ p.region := by
  let := remark_2_30 b.start.target
  obtain ⟨K,hc,hK⟩ := exists_compact_mem_nhds x
  let V : Opens R.space := ⟨interior K,isOpen_interior⟩
  obtain ⟨n,a⟩ := (s.windows hc V interior_subset).exists
  exact ⟨⟨V,n,a⟩,mem_interior_iff_mem_nhds.mpr hK⟩

def Stabilizes.tiles (s : b.Stabilizes) (x : R.space) : LimitGluing.Piece b.test :=
  (s.around x).choose.piece

theorem Stabilizes.covers (s : b.Stabilizes) : LimitGluing.Covers s.tiles :=
  fun x => ⟨x,(s.around x).choose_spec⟩

theorem Stabilizes.proper (s : b.Stabilizes) :
    IsProperMap (LimitGluing.projection s.tiles).val.base :=
  LimitGluing.proper _ b.start.target s.covers (fun x => (s.around x).choose.proper)

theorem Stabilizes.onto (s : b.Stabilizes) :
    Function.Surjective (LimitGluing.projection s.tiles).val.base := by
  intro x
  let p := (s.around x).choose
  obtain ⟨y,hy⟩ := (b.initial_over p.n).onto x
  have hy' : y ∈ preOpen (b.initial p.n) p.region := by
    change (b.initial p.n).val.base y ∈ p.region
    rw [hy]
    exact (s.around x).choose_spec
  let z : p.chart.space := ⟨y,hy'⟩
  refine ⟨(LimitGluing.enter s.tiles x).val.base z,?_⟩
  exact (LimitGluing.enter_base s.tiles x z).trans hy

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
