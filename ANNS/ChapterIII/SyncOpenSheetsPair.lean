module

public import ANNS.ChapterIII.SyncMinimalOpen

/-! # ANNS III.2.71–72. Common open charts on two distinct spaces of sheets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open ANNS.ChapterIII.Coherence OpenRestriction PointPrincipal Crossings
open StrictBlowup RegularCenter Along Monomial Reduction
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R S T L P Q U V N O X Y G J : LocRingSpC} {n m k l d e : ℕ}
variable {π : T ⟶ R} {ρ : L ⟶ S} {φ : U ⟶ P} {ψ : V ⟶ Q}
variable {τ : N ⟶ T} {θ : O ⟶ L} {ξ : X ⟶ U} {η : Y ⟶ V}
variable {Z K : Set R.space} {W E : Set S.space} {F : Set P.space} {H : Set Q.space}
variable {r : Route π k} {s : Route ρ l} {t : Route φ d} {u : Route ψ m}
variable {a : Pairs R S} {b : Pairs P Q}
variable {A M C : FiniteIdeal R} {B H₁ D : FiniteIdeal S}
    {A₁ : FiniteIdeal T} {B₁ : FiniteIdeal L} {P₀ M₀ : FiniteIdeal P} {Q₀ N₀ : FiniteIdeal Q}
    {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q}
    {i₁ : G ⟶ T} {j₁ : G ⟶ L} {f₁ : G ⟶ U} {g₁ : G ⟶ V}
    {i₂ : J ⟶ R} {j₂ : J ⟶ S} {f₂ : J ⟶ P} {g₂ : J ⟶ Q}
    {q : G ⟶ J} {j₃ : R ⟶ P} {j₄ : R ⟶ Q} {r₃ : T ⟶ U} {r₄ : T ⟶ V}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S} {x₀ : R.space}
variable {Γ : Comparisons R} {Δ : Comparisons S}
open LocalBlowups MinimalAmbient CompactPart
attribute [local instance] SharedOpen.lOpen SharedOpen.rOpen
variable {w : SharedOpen R S} {z : SharedOpen P Q}
    {r₁ : Route τ d} {s₁ : Route θ e} {t₁ : Route ξ k} {u₁ : Route η l}

theorem sheet_at {p : R ⟶ P} (a : OpenSheets p)
    [LocallyRingedSpace.IsOpenImmersion f.val] {u : R.space} {v : G.space}
    (e : f.val.base v = p.val.base u) :
    ∃ (J : LocRingSpC) (q : J ⟶ G) (i : J ⟶ R),
      LocallyRingedSpace.IsOpenImmersion q.val ∧ LocallyRingedSpace.IsOpenImmersion i.val ∧
      i ≫ p = q ≫ f ∧ ∃ x, q.val.base x = v ∧ i.val.base x = u := by
  obtain ⟨O,i,h,t,x,rfl⟩ := a u
  obtain ⟨J,q,⟨D⟩⟩ := inverse_image f (i ≫ p)
  obtain ⟨y,hy⟩ := D.above (x := x) ⟨v,e⟩
  have l : q.val.base y = v := (embedding f).injective
    ((D.point y).symm.trans (by rw [hy]; exact e.symm))
  exact ⟨J,q,D.lift ≫ i,open_square_other D,comp_open _ _,by rw [Category.assoc,D.comm],
    y,l,congrArg i.val.base hy⟩

theorem SharedOpen.on_sheets {p : R ⟶ P} {q : S ⟶ Q}
    (a : OpenSheets p) (b : OpenSheets q) {x : R.space} {y : S.space}
    (t : z.Matches (p.val.base x) (q.val.base y)) :
    ∃ w : SharedOpen R S, w.Matches x y ∧ ∀ r,
      z.Matches (p.val.base (w.left.val.base r)) (q.val.base (w.right.val.base r)) := by
  obtain ⟨v,e,t⟩ := t
  obtain ⟨M,f,i,hf,hi,l,s,hs,hx⟩ := sheet_at a e
  obtain ⟨N,g,j,hg,hj,k,u,hu,hy⟩ := sheet_at b t
  obtain ⟨J,w,⟨D⟩⟩ := inverse_image f g
  let _ := open_square_other D
  obtain ⟨r,hr⟩ := D.above (x := u) ⟨s,hs.trans hu.symm⟩
  have q₀ : w.val.base r = s := (embedding f).injective
    ((D.point r).symm.trans (by rw [hr,hu,hs]))
  refine ⟨⟨J,w ≫ i,D.lift ≫ j,comp_open _ _,comp_open _ _⟩,
    ⟨r,(congrArg i.val.base q₀).trans hx,(congrArg j.val.base hr).trans hy⟩,?_⟩
  intro o
  refine ⟨f.val.base (w.val.base o),(map_comp _ _ l _).symm,?_⟩
  exact (congrArg z.right.val.base (D.point o).symm).trans (map_comp _ _ k _).symm

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
