module

public import ANNS.ChapterIII.SyncChartLink

/-! # ANNS III.2.71–72. Common refinement of two auxiliary chart systems at a marked point -/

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
    {ℬ : Bridges R P} {ℭ : Bridges S Q}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : ι → Set S.space} {𝒞 : ι → Set G.space}
    {Γ : Comparisons R} {Δ : Comparisons S}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen
variable {p : P ⟶ R} {q₀ : Q ⟶ S} {hP : IsComplexManifold P} {hQ : IsComplexManifold Q}
    {ℬ₁ : Bridges T U} {ℭ₁ : Bridges L V}

theorem cover_at [LocallyRingedSpace.IsOpenImmersion i.val] (c : ℬ.Covers Z)
    {x : G.space} (v : i.val.base x ∈ Z) :
    ∃ (J : LocRingSpC) (w : J ⟶ G) (f : J ⟶ P), LocallyRingedSpace.IsOpenImmersion w.val ∧
      ℬ.part (w ≫ i) f ∧ x ∈ range w.val.base := by
  obtain ⟨N,d,e,u,m⟩ := c _ v
  let _ := ℬ.first u
  obtain ⟨J,t,⟨s⟩⟩ := inverse_image d i
  refine ⟨J,s.lift,t ≫ e,s.immersion,?_,s.above m⟩
  rw [s.comm]
  exact ℬ.restrict u t (open_square_other s)

theorem both_at [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (c : ℬ.Covers Z) (d : ℭ.Covers W)
    {x : G.space} (v : i.val.base x ∈ Z) (u : j.val.base x ∈ W) :
    ∃ (J : LocRingSpC) (w : J ⟶ G) (f : J ⟶ P) (g : J ⟶ Q),
      ℬ.part (w ≫ i) f ∧ ℭ.part (w ≫ j) g ∧ x ∈ range w.val.base := by
  obtain ⟨N,t,p,ht,r,y,rfl⟩ := cover_at (i := i) c v
  let _ := comp_open t j
  obtain ⟨J,w,g,hw,s,z,rfl⟩ := cover_at (i := t ≫ j) (x := y) d u
  refine ⟨J,w ≫ t,w ≫ p,g,?_,?_,z,rfl⟩
  · rw [Category.assoc]
    exact ℬ.restrict r w hw
  rwa [Category.assoc]

structure CenterOn (ℬ : Bridges R P) (A : FiniteIdeal R) (n : ℕ)
    (Z : Set R.space) (F : Set P.space) : Prop where
  subset : Z ⊆ locus A.ideal (n+1)
  match_on : ∀ {G : LocRingSpC} {i : G ⟶ R} {f : G ⟶ P}, ℬ.part i f →
    i.val.base ⁻¹' Z = f.val.base ⁻¹' F

theorem CenterOn.empty (ℬ : Bridges R P) (A : FiniteIdeal R) (n : ℕ) :
    CenterOn ℬ A n ∅ ∅ := ⟨empty_subset _,fun _ => rfl⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
