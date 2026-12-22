module

public import ANNS.ChapterIII.StableCompare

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

variable {b : Stages R W} {n m : ℕ} {B : Set (b.level n).space}

/-- Cancellation of open immersions over the complement, for a pair
of steps and their composite. -/
theorem away_cancel {f : T ⟶ R} {g : S ⟶ T}
    (ha : AnalyticSubset R W) (hf : Away f W) (hg : Away (g ≫ f) W) :
    Away g (f.val.base ⁻¹' W) := by
  let i := Modification.incl f ha
  let j := Modification.incl (g ≫ f) ha
  have hi := hf.test i fun x => x.property
  have hj := hg.test j fun x => x.property
  refine ⟨_,j,inferInstance,OpenLift.incl_range _ _,?_⟩
  have hs : range (j ≫ g).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range]
    rintro _ ⟨x,rfl⟩
    exact x.property
  let u := OpenLift.factor i (j ≫ g) hs
  have e : u ≫ i = j ≫ g := OpenLift.factor_comp _ _ _
  have hu : LocallyRingedSpace.IsOpenImmersion (u ≫ i ≫ f).val := by
    rw [← Category.assoc,e,Category.assoc]
    exact hj
  have := OpenRestriction.open_of_comp u hu
  rw [← e]
  exact comp_open _ _

theorem Settled.controls (a : b.Settled n B)
    (hs : B ⊆ (b.initial n).val.base ⁻¹' W) : b.Controls n B := by
  intro k
  have d : n ≤ n+k := Nat.le_add_right n k
  let p := b.between n (n+k) d
  have h := a.away (Nat.le_succ_of_le d)
  rw [b.between_succ d] at h
  have hw := away_cancel a.choose.analytic (a.away d) h
  obtain ⟨Z,hz⟩ : ∃ Z, Over (b.edge (n+k)) Z := by
    rcases b.stage (n+k) with a' | ⟨Z,a',_⟩
    · exact ⟨_,a'⟩
    exact ⟨Z,a'.over⟩
  refine ⟨p.val.base ⁻¹' B,⟨hz.source,hz.target,hz.sourceReduced,hz.targetReduced,
    hz.proper,hz.onto,analytic_preimage a.choose.analytic p,?_,hw⟩,subset_rfl⟩
  apply (b.initial_over (n+k+1)).dense.mono
  intro x hx hb
  have y := hs hb
  change ((b.edge (n+k) ≫ b.between n (n+k) d) ≫ b.initial n).val.base x ∈ W at y
  rw [← b.between_succ d,b.between_initial] at y
  exact hx y

/-- Stationarity is equivalent to the existence of one finite stage per
compact set whose bad set controls all subsequent modifications. -/
theorem stabilizes_iff_controls (b : Stages R W) :
    b.Stabilizes ↔ ∀ K : Set R.space, IsCompact K → ∃ n,
      ∃ B ⊆ (b.initial n).val.base ⁻¹' (W \ K),
        AnalyticSubset (b.level n) B ∧ b.Controls n B := by
  refine ⟨fun s K hk => ?_,b.stabilizes_of_one_stage⟩
  obtain ⟨n,B,hs,a⟩ := (s K hk).exists
  exact ⟨n,B,hs,a.choose.analytic,a.controls (hs.trans (preimage_mono sdiff_subset))⟩

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
