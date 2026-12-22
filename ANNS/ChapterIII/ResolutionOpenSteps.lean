module

public import ANNS.ChapterIII.ResolutionOpenStage

/-! # ANNS III.2.71–72. Restricting any finite sequence without increasing its length -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction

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
variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem restrict_steps (a : Steps π W n) :
    ∀ {T : LocRingSpC} (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      ∃ (S : LocRingSpC) (ρ : S ⟶ T) (m : ℕ), m ≤ n ∧
        Steps ρ (i.val.base ⁻¹' W) m ∧ Nonempty (Square i ρ π) := by
  induction a with
  | @iso R G π W h =>
    intro T i hi
    obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i π
    exact ⟨S,ρ,0,le_rfl,.iso (empty D h),⟨D⟩⟩
  | single h hz =>
    intro T i hi
    obtain ⟨S,ρ,u,D⟩ := restrict_stage i h
    rcases u with a|a
    · exact ⟨S,ρ,0,Nat.zero_le _,.iso a,D⟩
    exact ⟨S,ρ,1,le_rfl,.single a (preimage_mono hz),D⟩
  | comp _ _ ihf ihg =>
    intro T i hi
    obtain ⟨S,ρ,l,hl,t,⟨D⟩⟩ := ihf i
    obtain ⟨Q,τ,k,hk,s,⟨E⟩⟩ := ihg D.lift
    rw [← D.compare_set] at s
    exact ⟨Q,τ ≫ ρ,l+k,Nat.add_le_add hl hk,t.comp s,⟨D.compose E⟩⟩

theorem compare_square (D : Square i ρ π) {φ : L ⟶ T} (E : Square i φ π) :
    ∃ e : S ≅ L, e.hom ≫ E.lift = D.lift ∧ e.hom ≫ φ = ρ := by
  obtain ⟨e,he⟩ := compare_open D.lift E.lift (D.full.trans E.full.symm)
  have := OpenLift.mono i
  refine ⟨e,he,(cancel_mono i).mp ?_⟩
  rw [Category.assoc,← E.comm,← Category.assoc,he,D.comm]

theorem smooth_steps (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (a : Steps π W n) (k : IsComplexManifold G) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (m : ℕ), m ≤ n ∧
      Steps ρ (i.val.base ⁻¹' W) m ∧ IsComplexManifold S ∧ Nonempty (Square i ρ π) := by
  obtain ⟨S,ρ,m,r,t,⟨D⟩⟩ := restrict_steps a i
  exact ⟨S,ρ,m,r,t,manifold D.lift k,⟨D⟩⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction
