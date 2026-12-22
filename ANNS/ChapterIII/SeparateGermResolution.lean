module

public import ANNS.ChapterIII.SeparateGermTower

/-! # ANNS III.2.71–72. Finitely many singularities resolved from arbitrary local towers -/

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

theorem singular_from_towers (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) (f : ∀ x ∈ singular R, TowerNear R x snc) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      (snc → Simple T (π.val.base ⁻¹' singular R)) := by
  rw [← singular_support h] at hf f
  obtain ⟨n,T,π,s,k,d,_⟩ := (finite_iff (Base.singular h hr) hf).mpr
    (fun x hx => (f x hx).to_point h)
  rw [singular_support h] at s d
  have m := s.over (theorem_2_52 h).2.1 (dense_outside h hr)
  exact ⟨T,π,n,k,s,m,iso_regular m,d⟩

theorem germ_2_72 (h : IsComplexSpace R) (hr : Reduced R)
    (hf : (singular R).Finite) (f : ∀ x ∈ singular R, TowerNear R x True) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (n : ℕ), IsComplexManifold T ∧
      Steps π (singular R) n ∧ Over π (singular R) ∧ IsoOver π (smoothOpen R) ∧
      Simple T (π.val.base ⁻¹' singular R) := by
  obtain ⟨T,π,n,k,s,m,e,d⟩ := singular_from_towers h hr hf f
  exact ⟨T,π,n,k,s,m,e,d trivial⟩

theorem singular_near_compact (h : IsComplexSpace R) (hr : Reduced R)
    (hc : IsCompact K) (d : IsolatedAlong (singular R) K)
    (f : ∀ x ∈ K ∩ singular R, TowerNear R x snc) :
    ∃ U : Opens R.space, K ⊆ U ∧ (U : Set R.space) ∩ singular R = K ∩ singular R ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (n : ℕ), IsComplexManifold T ∧
        Steps π (singular (R.restrict U)) n ∧ Over π (singular (R.restrict U)) ∧
        IsoOver π (smoothOpen (R.restrict U)) ∧
        (snc → Simple T (π.val.base ⁻¹' singular (R.restrict U))) := by
  rw [← singular_support h] at d f
  obtain ⟨U,hu,e,n,T,π,t,k,s,_⟩ := solve_near (Base.singular h hr) hc d
    (fun x hx => (f x hx).to_point h)
  have a := (Base.singular h hr).pull (inclusion R U)
  have m := t.over a.analytic a.dense
  rw [singular_support h] at e
  rw [Resolution.restrict,singular_ideal_pull,
    singular_support (space_out (inclusion R U) h)] at t s m
  exact ⟨U,hu,e,T,π,n,k,t,m,iso_regular m,s⟩

theorem germ_2_71 (h : IsComplexManifold R) (hi : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hc : IsCompact K) (d : IsolatedAlong I.support K)
    (f : ∀ x ∈ K ∩ I.support, ∃ (L : LocRingSpC) (b : L ⟶ R),
      LocallyRingedSpace.IsOpenImmersion b.val ∧ x ∈ range b.val.base ∧
        ∃ (S : LocRingSpC) (σ : S ⟶ L), LogResolution (extendIdeal b I) σ) :
    ∃ U : Opens R.space, K ⊆ U ∧ ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (Resolution.restrict I U) π),
        ∃! D : Cartier.Divisor T,
          (∃ hD : Effective D, extendIdeal π (Resolution.restrict I U) = Twist.ideal hD) ∧
          Crossings.HasSNC (toWeil a.smooth D) := by
  obtain ⟨U,hu,T,π,a⟩ := (local_log_iff (Base.manifold h hi hn) hc d).mpr f
  exact ⟨U,hu,T,π,a,a.formula_168⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.IdentityGluing.Separated
