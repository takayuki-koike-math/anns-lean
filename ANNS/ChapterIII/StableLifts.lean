module

public import ANNS.ChapterIII.StableCover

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

variable {b : Stages R W} {f : T ⟶ R}

/-- Admissibility descends from open charts. For a fixed finite stage the
lifts agree on overlaps because they agree away from the exceptional set. -/
theorem local_admits (h : IsComplexSpace T) (g : ∀ x : T.space,
    ∃ (L : LocRingSpC) (i : L ⟶ T), LocallyRingedSpace.IsOpenImmersion i.val ∧
      x ∈ range i.val.base ∧ b.Admits (i ≫ f)) : b.Admits f := by
  refine ⟨?_,?_,?_⟩
  · intro x
    obtain ⟨L,i,hi,⟨y,rfl⟩,a⟩ := g x
    exact reduced_in i a.1 y
  · intro x
    obtain ⟨L,i,hi,⟨y,rfl⟩,a⟩ := g x
    exact (closure_mono (image_preimage_subset i.val.base (f.val.base ⁻¹' Wᶜ))) (image_closure_subset_closure_image i.val.base.hom.continuous
        (mem_image_of_mem _ (a.2.1 y)))
  intro n
  let Q := fun {L : LocRingSpC} (i : L ⟶ T) (v : L ⟶ b.level n) =>
    b.Admits (i ≫ f) ∧ v ≫ b.initial n = i ≫ f
  have res : ∀ {L G : LocRingSpC} (i : L ⟶ T) (v : L ⟶ b.level n) (j : G ⟶ L),
      LocallyRingedSpace.IsOpenImmersion i.val → LocallyRingedSpace.IsOpenImmersion j.val →
      Q i v → Q (j ≫ i) (j ≫ v) := by
    rintro L G i v j _ _ ⟨a,e⟩
    unfold Q
    rw [Category.assoc,Category.assoc,e]
    exact ⟨a.restrict j,rfl⟩
  have uniq : ∀ {L : LocRingSpC} (i : L ⟶ T) (u v : L ⟶ b.level n),
      LocallyRingedSpace.IsOpenImmersion i.val → Q i u → Q i v → u = v := by
    intro L i u v hi hu hv
    exact hu.1.unique (space_out i h) hu.2 hv.2
  have loc (x : T.space) : ∃ (L : LocRingSpC) (i : L ⟶ T) (v : L ⟶ b.level n),
      LocallyRingedSpace.IsOpenImmersion i.val ∧ x ∈ range i.val.base ∧ Q i v := by
    obtain ⟨L,i,hi,hx,a⟩ := g x
    obtain ⟨v,e⟩ := a.2.2 n
    exact ⟨L,i,v,hi,hx,a,e⟩
  obtain ⟨u,hu⟩ := Descent.assemble Q res uniq loc
  refine ⟨u,Descent.hom_ext fun x => ?_⟩
  obtain ⟨L,i,hi,hx,_,e⟩ := hu x
  exact ⟨L,i,hi,hx,(Category.assoc _ _ _).symm.trans e⟩

end Stages


end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Stationary
