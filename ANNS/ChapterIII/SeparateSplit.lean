module

public import ANNS.ChapterIII.SeparatePrefix

/-! # ANNS III.2.71–72. Splitting every finite resolution before the first manifold stage -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated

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

def SmoothSplit (ρ : S ⟶ T) (A : Set T.space) (n : ℕ) : Prop :=
  ∃ (U : LocRingSpC) (u : U ⟶ T) (v : S ⟶ U) (l k : ℕ),
    ρ = v ≫ u ∧ l+k = n ∧ Extensible u A l ∧ IsComplexManifold U ∧
      Steps v (u.val.base ⁻¹' A) k

theorem split_at_start (a : Steps ρ A n) (h : IsComplexManifold T) :
    SmoothSplit ρ A n :=
  ⟨T,𝟙 T,ρ,0,n,(Category.comp_id ρ).symm,zero_add _,Extensible.identity h,h,a⟩

theorem split_at_end (a : Extensible ρ A n) (h : IsComplexManifold S) :
    SmoothSplit ρ A n :=
  ⟨S,ρ,𝟙 S,n,0,(Category.id_comp ρ).symm,rfl,a,h,
    Steps.identity (example_2_31_i h) (Components.manifold_reduced h) _⟩

theorem SmoothSplit.append (a : SmoothSplit ρ A n) (d : Steps τ (ρ.val.base ⁻¹' A) m) :
    SmoothSplit (τ ≫ ρ) A (n+m) := by
  obtain ⟨U,u,v,l,k,rfl,rfl,e,h,g⟩ := a
  exact ⟨U,u,τ ≫ v,l,k+m,(Category.assoc _ _ _).symm,(Nat.add_assoc _ _ _).symm,
    e,h,g.comp d⟩

theorem SmoothSplit.prepend (a : Extensible ρ A n)
    (d : SmoothSplit τ (ρ.val.base ⁻¹' A) m) :
    SmoothSplit (τ ≫ ρ) A (n+m) := by
  obtain ⟨U,u,v,l,k,rfl,rfl,e,h,g⟩ := d
  exact ⟨U,u ≫ ρ,v,n+l,k,Category.assoc _ _ _,Nat.add_assoc _ _ _,a.comp e,h,g⟩

theorem split_or_extend (a : Steps ρ A n) : Extensible ρ A n ∨ SmoothSplit ρ A n := by
  induction a with
  | iso m => exact Or.inl (Extensible.iso m)
  | single b hz =>
    cases b with
    | point h hp => exact Or.inr (split_at_start (.single (.point h hp) hz) h)
    | @chart X _ _ _ M p n c =>
      exact Or.inr (split_at_start (.single (.chart c) hz) M.manifold)
    | universal m s d => exact Or.inl (Extensible.center m s d hz)
  | comp _ g ihf ihg =>
    rcases ihf with e|s
    · rcases ihg with d|t
      · exact Or.inl (e.comp d)
      exact Or.inr (t.prepend e)
    exact Or.inr (s.append g)

theorem split_steps (a : Steps ρ A n) (h : IsComplexManifold S) : SmoothSplit ρ A n :=
  (split_or_extend a).elim (fun e => split_at_end e h) id

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
