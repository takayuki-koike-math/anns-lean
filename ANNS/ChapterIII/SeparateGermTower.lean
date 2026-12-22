module

public import ANNS.ChapterIII.SeparateGermCompact

/-! # ANNS III.2.71–72. A resolution tower gives finite solutions near every point -/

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
variable {I : DefiningIdeal R}
open LocalEquation
open Reduction
variable {α : Type} {F : Finset α} {P : α → Set R.space} {r : α → ℕ}
    {snc inv : Prop}
open OpenRestriction
variable {x : R.space} {K : Set R.space}

/-- The tower is an input only on a neighborhood. -/
def TowerNear (R : LocRingSpC) (x : R.space) (snc : Prop) : Prop :=
  ∃ (L : LocRingSpC) (b : L ⟶ R), LocallyRingedSpace.IsOpenImmersion b.val ∧
    x ∈ range b.val.base ∧ ∃ (S : LocRingSpC) (σ : S ⟶ L),
      IsComplexManifold S ∧ Nonempty (Tower σ (singular L)) ∧
        (snc → Simple S (σ.val.base ⁻¹' singular L))

theorem tower_near_point (h : IsComplexSpace R) (k : IsComplexManifold G)
    (t : Tower π (singular R)) (d : snc → Simple G (π.val.base ⁻¹' singular R))
    (x : R.space) : NearPoint (singularIdeal R) x snc False := by
  let := remark_2_30 h
  obtain ⟨K,hc,hx,_⟩ := exists_compact_between (isCompact_singleton (x := x))
    isOpen_univ (subset_univ _)
  let U : Opens R.space := ⟨interior K,isOpen_interior⟩
  let j := inclusion R U
  obtain ⟨S,ρ,⟨D⟩⟩ := inverse_image j π
  have hs : range j.val.base ∩ singular R ⊆ K := by
    rw [OpenLift.incl_range]
    exact inter_subset_left.trans interior_subset
  obtain ⟨n,u⟩ := Levels.finite_on t D hc hs
  refine ⟨_,j,inferInstance,⟨⟨x,hx (mem_singleton x)⟩,rfl⟩,n,S,ρ,?_,
    OpenRestriction.manifold D.lift k,fun c => ?_,fun v => False.elim v⟩
  · rwa [extend_support,singular_support h]
  rw [extend_support,singular_support h]
  exact simple_square D (d c)

theorem NearPoint.push (b : L ⟶ R) [LocallyRingedSpace.IsOpenImmersion b.val]
    {z : L.space} (a : NearPoint (extendIdeal b I) z snc inv) :
    NearPoint I (b.val.base z) snc inv := by
  obtain ⟨T,i,hi,⟨x,rfl⟩,n,t⟩ := a
  exact ⟨T,i ≫ b,comp_open _ _,⟨x,rfl⟩,n,by rwa [extend_comp]⟩

theorem TowerNear.to_point (h : IsComplexSpace R) (f : TowerNear R x snc) :
    NearPoint (singularIdeal R) x snc False := by
  obtain ⟨L,b,hb,⟨z,rfl⟩,S,σ,k,⟨t⟩,d⟩ := f
  apply NearPoint.push b
  rw [singular_ideal_pull]
  exact tower_near_point (space_out b h) k t d z

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
