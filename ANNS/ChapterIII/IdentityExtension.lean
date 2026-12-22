module

public import ANNS.ChapterIII.IdentitySquare

/-! # ANNS III.2.71–72. Extending a modification by the identity off a closed set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing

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

/-- Combine a modification over the given open with the identity over the complement.
The two squares identify the *whole* preimages of these opens. -/
theorem identity_extension (i : T ⟶ R) (b : L ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion b.val]
    (hb : range b.val.base = Wᶜ) (a : Over ρ (i.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R),
      Nonempty (Square i ρ π) ∧ Nonempty (Square b (𝟙 L) π) := by
  obtain ⟨C,α,hα,hf,ha⟩ := a.away
  have hα' := comp_open (α ≫ ρ) i
  obtain ⟨β,hβ,e⟩ := sub_open ((α ≫ ρ) ≫ i) b (by
    rw [hb]
    rintro _ ⟨z,rfl⟩
    exact (show α.val.base z ∈ ρ.val.base ⁻¹' (i.val.base ⁻¹' W)ᶜ from hf.le ⟨z,rfl⟩))
  have eq : α ≫ ρ ≫ i = β ≫ b := (Category.assoc α ρ i).symm.trans e.symm
  obtain ⟨Y⟩ := union_exists α β (ρ ≫ i) b eq
  obtain ⟨π,⟨hl,hr⟩,_⟩ := Y.descend (ρ ≫ i) b eq
  have hi (z : C.space) : Y.left.val.base (α.val.base z) =
      Y.right.val.base (β.val.base z) :=
    congrArg (fun k : C ⟶ Y.total => k.val.base z) Y.condition
  have h₁ : range Y.left.val.base = π.val.base ⁻¹' range i.val.base := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      rw [mem_preimage,map_comp _ _ hl]
      exact ⟨ρ.val.base x,rfl⟩
    intro hy
    rcases Y.cover y with h | ⟨l,rfl⟩
    · exact h
    rw [mem_preimage,map_comp _ _ hr] at hy
    obtain ⟨t,ht⟩ := hy
    obtain ⟨x,rfl⟩ := a.onto t
    have hx : x ∈ range α.val.base := by
      rw [hf]
      change i.val.base (ρ.val.base x) ∈ Wᶜ
      rw [ht,← hb]
      exact ⟨l,rfl⟩
    obtain ⟨z,rfl⟩ := hx
    have hbl : β.val.base z = l :=
      (embedding b).injective ((map_comp β b e z).trans ht)
    exact ⟨_,(hi z).trans (congrArg Y.right.val.base hbl)⟩
  have h₂ : range Y.right.val.base = π.val.base ⁻¹' range b.val.base := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      rw [mem_preimage,map_comp _ _ hr]
      exact ⟨x,rfl⟩
    intro hy
    rcases Y.cover y with ⟨x,rfl⟩ | h
    · rw [mem_preimage,map_comp _ _ hl,hb] at hy
      have hx : x ∈ range α.val.base := hf.ge hy
      obtain ⟨z,rfl⟩ := hx
      exact ⟨_,(hi z).symm⟩
    exact h
  exact ⟨Y.total,π,⟨⟨Y.left,Y.left_open,hl,h₁⟩⟩,
    ⟨⟨Y.right,Y.right_open,hr.trans (Category.id_comp b).symm,h₂⟩⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing
