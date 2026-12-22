module

public import ANNS.ChapterIII.InitialResolutionBound

/-! # ANNS III.2.71–72. Two local criteria with a single blow-up -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification IdentityGluing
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
open OpenRestriction Separated
variable {x : R.space} {K : Set R.space}
open PointBlowup PointPrincipal
open IsLocalRing

theorem isolate_pull (i : T ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    {y : T.space} (v : ∃ V, IsOpen V ∧ V ∩ I.support = {i.val.base y}) :
    ∃ U, IsOpen U ∧ U ∩ (extendIdeal i I).support = {y} := by
  obtain ⟨V,hv,e⟩ := v
  refine ⟨i.val.base ⁻¹' V,hv.preimage (embedding i).continuous,?_⟩
  rw [extend_support,← preimage_inter,e]
  ext z
  exact (embedding i).injective.eq_iff

theorem InitialAt.bound (a : InitialAt I x) (hc : I.IsCoherent)
    (v : ∃ V, IsOpen V ∧ V ∩ I.support = {x}) : BoundAt I x 1 := by
  obtain ⟨X,u,hx,k,M,j,p,n,m,c,hj,rfl,d⟩ := a
  have h := extend_coherent j (example_2_31_i M.manifold) hc
  exact BoundAt.map (y := p) j ((along_full c d).bound h (isolate_pull j v))

theorem reduction_bound (h : IsComplexManifold R) (hc : I.IsCoherent)
    (hn : NonzeroOnComponents I) (hx : x ∈ I.support) (a : ReducesPower (I.atPoint x) m)
    (v : ∃ V, IsOpen V ∧ V ∩ I.support = {x}) : BoundAt I x 1 := by
  obtain ⟨G,π,s⟩ := along_one h (hn.dense h hc.1) hx a
  exact s.bound hc v

theorem bound_one (h : IsComplexManifold R) (hc : I.IsCoherent) (hn : NonzeroOnComponents I)
    (d : IsolatedAlong I.support K) (hx : x ∈ K ∩ I.support)
    (a : InitialAt I x ∨ ∃ m, ReducesPower (I.atPoint x) m) :
    BoundAt I x 1 := by
  rcases a with a|⟨m,hm⟩
  · exact a.bound hc (d x hx)
  exact reduction_bound h hc hn hx.2 hm (d x hx)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.PointPrincipal
