module

public import ANNS.ChapterIII.ResolutionTowerBound

/-! # ANNS III.2.71–72. Open subspaces and relatively compact pieces of a desingularization -/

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
variable [LocallyRingedSpace.IsOpenImmersion i.val]

theorem pull_singular (D : Square i ρ π) (t : Tower π (singular R)) :
    ∃ u : Tower ρ (singular T), Nonempty (TowerSquare i u t) := by
  rw [← SingularLocus.preimage_open i]
  exact ⟨pull t D,⟨comparison t D⟩⟩

theorem singular_tower (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexManifold G)
    (t : Tower π (singular R)) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (u : Tower ρ (singular T)),
      IsComplexManifold S ∧ Over ρ (singular T) ∧ IsoOver ρ (smoothOpen T) ∧
      Nonempty (TowerSquare i u t) := by
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image i π
  obtain ⟨u,c⟩ := pull_singular D t
  have a := modification D (t.modification (theorem_2_52 h).2.1 (dense_outside h hr))
  rw [SingularLocus.preimage_open] at a
  exact ⟨S,ρ,u,manifold D.lift k,a,iso_regular a,c⟩

theorem singular_on (D : Square i ρ π) (t : Tower π (singular R))
    {K : Set R.space} (hk : IsCompact K) (hs : range i.val.base ∩ singular R ⊆ K) :
    ∃ n, Steps ρ (singular T) n := by
  rw [← SingularLocus.preimage_open i]
  exact finite_on t D hk hs

theorem relatively_compact (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexManifold G)
    (t : Tower π (singular R)) (a : Simple G (π.val.base ⁻¹' singular R))
    (hc : IsCompact (closure (range i.val.base))) :
    ∃ (S : LocRingSpC) (ρ : S ⟶ T) (n : ℕ),
      IsComplexManifold S ∧ Steps ρ (singular T) n ∧ Over ρ (singular T) ∧
      IsoOver ρ (smoothOpen T) ∧ Simple S (ρ.val.base ⁻¹' singular T) ∧
      Nonempty (Square i ρ π) := by
  obtain ⟨S,ρ,_,s,m,e,⟨u⟩⟩ := singular_tower i h hr k t
  obtain ⟨n,b⟩ := singular_on u.total t hc (inter_subset_left.trans subset_closure)
  refine ⟨S,ρ,n,s,b,m,e,?_,⟨u.total⟩⟩
  rw [← SingularLocus.preimage_open i]
  exact simple_square u.total a

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.OpenRestriction.Levels
