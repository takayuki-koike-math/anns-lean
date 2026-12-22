module

public import ANNS.ChapterIII.ResolutionOpenLog
public import ANNS.ChapterIII.RelativeRestriction

/-! # ANNS III.2.71–72. Inductively choosing the restricted stages of a tower -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification
attribute [local instance] OpenLift.incl_open
variable {G : LocRingSpC} {i : T ⟶ R} {ρ : S ⟶ T} {π : G ⟶ R} {b : L ⟶ R}
    {W : Set R.space}
attribute [local instance] Square.immersion
variable {A : Set T.space} {n : ℕ}
variable {Z : Set R.space} {m k : ℕ} {N Q : LocRingSpC}
    {σ : N ⟶ L} {τ : Q ⟶ S}
open PointPrincipal Cartier Cartier.Pullback Crossings
open Reduction
variable {I : DefiningIdeal R}
variable (t : Tower π W)

structure Level (i : T ⟶ R) {G : LocRingSpC} (π : G ⟶ R) where
  obj : LocRingSpC
  map : obj ⟶ T
  square : Square i map π

theorem first (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Nonempty (Level i (t.initial 0)) := by
  obtain ⟨L,p,⟨D⟩⟩ := inverse_image i (t.initial 0)
  exact ⟨⟨L,p,D⟩⟩

def Admissible (v : S ⟶ T) (A : Set T.space) : Prop :=
  Over v ∅ ∨ ∃ Z, Stage v Z ∧ Z ⊆ A

theorem choose_edge (n : ℕ) (d : Level i (t.initial n)) :
    ∃ (L : LocRingSpC) (v : L ⟶ d.obj),
      Admissible v (d.map.val.base ⁻¹' (i.val.base ⁻¹' W)) ∧
      Nonempty (Square d.square.lift v (t.edge n)) := by
  rcases t.stage n with h|⟨Z,s,hz⟩
  · obtain ⟨L,v,⟨D⟩⟩ := inverse_image d.square.lift (t.edge n)
    exact ⟨L,v,Or.inl (empty D h),⟨D⟩⟩
  obtain ⟨L,v,h,D⟩ := restrict_stage d.square.lift s
  refine ⟨L,v,?_,D⟩
  rcases h with k|k
  · exact Or.inl k
  rw [d.square.compare_set]
  exact Or.inr ⟨_,k,preimage_mono hz⟩

theorem advance (n : ℕ) (d : Level i (t.initial n)) :
    ∃ (u : Level i (t.initial (n+1))) (v : u.obj ⟶ d.obj),
      Admissible v (d.map.val.base ⁻¹' (i.val.base ⁻¹' W)) ∧
      u.map = v ≫ d.map ∧ u.square.lift ≫ t.edge n = v ≫ d.square.lift := by
  obtain ⟨L,v,h,⟨B⟩⟩ := choose_edge t n d
  let D : Square i (v ≫ d.map) (t.initial (n+1)) :=
    ⟨B.lift,B.immersion,by
      rw [t.next,← Category.assoc,B.comm,Category.assoc,d.square.comm,Category.assoc],
      by rw [B.full,d.square.full,t.next]; rfl⟩
  exact ⟨⟨L,v ≫ d.map,D⟩,v,h,rfl,B.comm⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels
