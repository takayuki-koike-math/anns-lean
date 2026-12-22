module

public import ANNS.ChapterIII.SyncNearContact

/-! # ANNS III.2.71–72. Relating the two systems of local choices over ambient charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}

/-- Over a common chart of two different ambient spaces the two
auxiliary arrows correspond up to a differential change of coordinates. -/
def ChartLink (ℬ : Bridges R P) (ℭ : Bridges S Q) (A : FiniteIdeal R)
    (n : ℕ) (a : Pairs R S) (b : Pairs P Q) : Prop :=
  ∀ {G : LocRingSpC} {i : G ⟶ R} {j : G ⟶ S} {f : G ⟶ P} {g : G ⟶ Q},
    ℬ.part i f → ℭ.part j g → a.relates i j →
    ∀ h : IsComplexManifold G, Correspond b h (A.pull i) n f g

theorem ChartLink.flip (v : ChartLink ℬ ℭ A n a b) (u : a.Keeps A B) :
    ChartLink ℭ ℬ B n a.flip b.flip := by
  intro G j i g f d c e h
  let _ := ℬ.first c
  let _ := ℭ.first d
  rw [← u e]
  exact (v c d e h).flip

theorem ChartLink.over [Fintype ι]
    (s : Contact hP (A.pull p) n M₀) (t : Contact hQ (B.pull q₀) n N₀)
    (d : Boundary (augmented M₀.ideal.support (inverse p ℱ)))
    (c : Boundary (augmented N₀.ideal.support (inverse q₀ ℋ)))
    (u : a.Keeps A B) (l : a.Labels ℱ ℋ) (F : Set P.space) (H : Set Q.space) :
    ChartLink (Bridges.overMap p F) (Bridges.overMap q₀ H) A n a
      (axisMatch ((A.pull p).homogenize hP n) ((B.pull q₀).homogenize hQ n)
        M₀.ideal.support N₀.ideal.support p q₀ ℱ ℋ) := by
  intro G i j f g r w e h
  let _ := r.1
  let _ := w.1
  let _ := r.2.1
  let _ := w.2.1
  have m : A.pull i = B.pull j := u e
  have y : inverse i ℱ = inverse j ℋ := funext fun k => l k e
  refine Correspond.contact (ℱ := inverse i ℱ) (Bridges.over_contact r h s) ?_
    (Bridges.over_boundary r d) ?_ (Bridges.over_homogenize r A n hP h) ?_
    (Bridges.over_labels r ℱ) ?_
  · rw [m]
    exact Bridges.over_contact w h t
  · rw [y]
    exact Bridges.over_boundary w c
  · rw [m]
    exact Bridges.over_homogenize w B n hQ h
  rw [y]
  exact Bridges.over_labels w ℋ

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
