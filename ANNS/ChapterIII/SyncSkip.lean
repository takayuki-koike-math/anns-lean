module

public import ANNS.ChapterIII.SyncOpen

/-! # ANNS III.2.71–72. One-sided changes off the common open charts -/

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
variable {R S T L G N Q P : LocRingSpC} {n m k d l : ℕ} {ι σ : Type}
variable {π : T ⟶ R} {ρ : L ⟶ S} {τ : N ⟶ T} {θ : Q ⟶ L}
variable {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ T} {g : G ⟶ L} {q : P ⟶ G}
variable {Z K U : Set R.space} {W E V : Set S.space} {X : Set T.space} {Y : Set L.space}
variable {A M : FiniteIdeal R} {B H₁ : FiniteIdeal S} {C : FiniteIdeal T} {D : FiniteIdeal L}
variable {r : Route π k} {s : Route ρ l} {t : Route τ d} {u : Route θ m}
variable {F : ι → Set R.space} {H : ι → Set S.space}
variable {a : Pairs R S}

namespace Pairs

theorem open_above (b : Over π Z)
    [LocallyRingedSpace.IsOpenImmersion i.val] (u : Square i q π) (v : i.val.base ⁻¹' Z = ∅) :
    LocallyRingedSpace.IsOpenImmersion q.val := by
  have t := b.away.test u.lift (by
    intro x
    rw [u.point]
    exact fun l => (v.le (show q.val.base x ∈ i.val.base ⁻¹' Z from l)).elim)
  rw [u.comm] at t
  exact open_of_comp _ t

/-- A change only on the first side, with empty center on every common
open. The map on this side can be any modification over its support. -/
theorem Generated.left_off (e : a.Generated) (b : Over π Z) (v : a.Fixed Z ∅) :
    (a.left π).Generated := by
  intro G f j k w r
  obtain ⟨P,i,u,p,hi,hu,m,l,t⟩ := e w r
  obtain ⟨Q,q,⟨d⟩⟩ := inverse_image i π
  have := open_above b d (v m)
  obtain ⟨g,hg,hq⟩ := factor_squares d l
  refine ⟨Q,d.lift,q ≫ u,g,d.immersion,comp_open _ _,?_,hg.symm,?_⟩
  · change a.relates (d.lift ≫ π) (q ≫ u)
    rw [d.comm]
    exact a.precomp m q
  · rw [← Category.assoc,hq,t]

theorem Generated.right_off (e : a.Generated) (c : Stage ρ W) (v : a.Fixed ∅ W) :
    (a.right ρ).Generated := by
  intro G i g k w r
  obtain ⟨P,u,j,p,hu,hj,m,l,t⟩ := e w ((Route.blow c).comp r)
  obtain ⟨Q,q,⟨d⟩⟩ := inverse_image j ρ
  have := open_above c.over d (v m).symm
  obtain ⟨f,hf,hq⟩ := factor_squares d t
  refine ⟨Q,q ≫ u,d.lift,f,comp_open _ _,d.immersion,?_,?_,hf.symm⟩
  · change a.relates (q ≫ u) (d.lift ≫ ρ)
    rw [d.comm]
    exact a.precomp m q
  · rw [← Category.assoc,hq,l]

theorem Fixed.left (p : a.Fixed Z W) (e : a.Generated) (π : T ⟶ R) :
    (a.left π).Fixed (π.val.base ⁻¹' Z) W :=
  fun {_ _ j} _ _ h => p.along e h (.chart j)

theorem Fixed.right (p : a.Fixed Z W) (e : a.Generated) (s : Route ρ l) :
    (a.right ρ).Fixed Z (ρ.val.base ⁻¹' W) :=
  fun {_ _ g} _ _ h => p.along e h (s.comp (.chart g))

theorem Keeps.left (p : a.Keeps A B) (e : a.Generated) (π : T ⟶ R) :
    (a.left π).Keeps (A.pull π) B := by
  intro G f j _ _ h
  rw [← FiniteIdeal.pull_comp]
  exact p.along e h (.chart j)

theorem Keeps.right (p : a.Keeps A B) (e : a.Generated) (s : Route ρ l) :
    (a.right ρ).Keeps A (B.pull ρ) := by
  intro G i g _ _ h
  rw [← FiniteIdeal.pull_comp]
  exact p.along e h (s.comp (.chart g))

end Pairs

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
