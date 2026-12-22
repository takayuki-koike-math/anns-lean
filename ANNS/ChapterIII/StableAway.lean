module

public import ANNS.ChapterIII.StableLimit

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
variable {b : Stages R W} (s : b.Stabilizes)

/-- A projection to any stage over which an open window has already
stabilized has a unique section there. -/
theorem section_of_admits {n : ℕ} {i : T ⟶ b.level n}
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : b.Admits (i ≫ b.initial n)) : ∃ u : T ⟶ s.space, u ≫ s.tail n = i := by
  have h := space_out i (b.initial_over n).source
  obtain ⟨u,e,_⟩ := LimitGluing.lift s.tiles s.covers _ h a
  refine ⟨u,a.unique h ?_ rfl⟩
  rw [Category.assoc,s.factor]
  exact e

theorem open_tail {n : ℕ} {i : T ⟶ b.level n}
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : b.Admits (i ≫ b.initial n))
    (j : S ⟶ s.space) [LocallyRingedSpace.IsOpenImmersion j.val]
    (e : range j.val.base = (s.tail n).val.base ⁻¹' range i.val.base) :
    LocallyRingedSpace.IsOpenImmersion (j ≫ s.tail n).val := by
  obtain ⟨u,hu⟩ := s.section_of_admits a
  have hs : range u.val.base ⊆ range j.val.base := by
    rw [e]
    rintro _ ⟨x,rfl⟩
    exact ⟨x,congrArg (fun v : T ⟶ b.level n => v.val.base x) hu.symm⟩
  have ht : range (j ≫ s.tail n).val.base ⊆ range i.val.base := by
    rintro _ ⟨x,rfl⟩
    exact e.le (mem_range_self _)
  let w := OpenLift.factor j u hs
  let v := OpenLift.factor i (j ≫ s.tail n) ht
  have hw : w ≫ j = u := OpenLift.factor_comp _ _ _
  have hv : v ≫ i = j ≫ s.tail n := OpenLift.factor_comp _ _ _
  have h₁ : w ≫ v = 𝟙 _ := by
    let := OpenLift.mono i
    apply (cancel_mono i).mp
    rw [Category.assoc,hv,← Category.assoc,hw,hu,Category.id_comp]
  have h₂ : v ≫ w = 𝟙 _ := by
    let := OpenLift.mono j
    apply (cancel_mono j).mp
    rw [Category.assoc,hw,Category.id_comp]
    have h : (v ≫ u) ≫ s.mapTo = j ≫ s.mapTo := by
      rw [← s.factor n,← Category.assoc,Category.assoc v u,hu,hv,Category.assoc]
    exact LimitGluing.local_unique s.tiles s.covers (j ≫ s.mapTo) (space_out j s.space_complex)
      (s.admits.restrict j) h rfl
  let E : S ≅ T := ⟨v,w,h₂,h₁⟩
  rw [← hv]
  have := iso_open E
  exact comp_open E.hom i

theorem away {n : ℕ} {B : Set (b.level n).space}
    (a : b.Settled n B) : Away (s.tail n) B := by
  let U := outside a.choose.analytic
  let i := inclusion (b.level n) U
  let j := inclusion s.space (preOpen (s.tail n) U)
  have e : range j.val.base = (s.tail n).val.base ⁻¹' Bᶜ := OpenLift.incl_range _ _
  refine ⟨_,j,OpenLift.incl_open _ _,e,s.open_tail (i := i) ?_ j ?_⟩
  · exact a.admits i fun p => p.property
  · rw [e,OpenLift.incl_range]
    rfl

end Stages.Stabilizes


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
