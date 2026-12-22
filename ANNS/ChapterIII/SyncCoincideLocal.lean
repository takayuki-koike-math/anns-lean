module

public import ANNS.ChapterIII.SyncOneLink

/-! # ANNS III.2.71–72. Locality of coincidence over an arbitrary, possibly noncompact open -/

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
variable {xs ys : List (ℚ × Event R)} {a₀ b₀ : Event R} {d₀ : ℚ}
    {D₀ : CompactExhaustion R.space} {atlas : ResolutionAtlas π}
variable {as₀ bs₀ cs₀ : List (Event R)}
variable {u v w₀ : Vertex R}
variable {σ : L ⟶ R} {ψ₀ : S ⟶ R} {q₀ : J ⟶ G}
variable {A₀ B₀ C₀ : LowerSet ℚ}
attribute [local instance] LocalBlowups.Chart.opened
variable {τ₀ : L ⟶ T} {p₁ : N ⟶ J}
    {x : AtCut D₀ atlas B₀ u} {y : AtCut D₀ atlas C₀ v}
variable {p : N ⟶ P} {j₀ : P ⟶ R} {A₂ B₂ : Set T.space}
variable {t₀ : ℚ} {X₀ : AtCut D₀ atlas (LowerSet.Iio t₀) u} {Y₀ : AtCut D₀ atlas (LowerSet.Iic t₀) v}

namespace Coincide

variable [LocallyRingedSpace.IsOpenImmersion i.val]

/-- It is sufficient to compare the two projections on an open
cover of the test object. -/
theorem of_cover (a : Over π Z) (b : Over σ Z)
    (h : ∀ x : G.space, ∃ (P : LocRingSpC) (j : P ⟶ G)
      (_ : LocallyRingedSpace.IsOpenImmersion j.val)
      (_ : LocallyRingedSpace.IsOpenImmersion (j ≫ i).val),
      x ∈ range j.val.base ∧ Coincide (j ≫ i) π σ) :
    Coincide i π σ := by
  obtain ⟨J,q,⟨d⟩⟩ := inverse_image i π
  obtain ⟨N,p,⟨e⟩⟩ := inverse_image i σ
  have c : EqualNear q p := by
    intro x
    obtain ⟨P,j,hj,hji,l,m⟩ := h x
    obtain ⟨U,f,⟨s⟩⟩ := inverse_image j q
    obtain ⟨t⟩ := m.exchange (nested d s)
    obtain ⟨v⟩ := inside e t rfl
    exact ⟨P,j,hj,l,Coincide.of_pair s v⟩
  have f := OpenRestriction.modification d a
  have g := OpenRestriction.modification e b
  obtain ⟨u,m,_⟩ := c.iso f g f.dense g.dense
  let _ := iso_open u
  apply of_pair d
  refine ⟨u.hom ≫ e.lift,comp_open _ _,?_,?_⟩
  · rw [Category.assoc,e.comm,← Category.assoc,m]
  · rw [← e.full]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨u.hom.val.base x,rfl⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨x,hx⟩ := (underlyingHomeo u).surjective y
      exact ⟨x,congrArg e.lift.val.base hx⟩

end Coincide

theorem same_steps_on_square [LocallyRingedSpace.IsOpenImmersion i.val]
    {p : N ⟶ G} (a : Over π Z) (d : Square i q₀ π) (e : Square i p π)
    (s : Steps p (i.val.base ⁻¹' Z) k) : Steps q₀ (i.val.base ⁻¹' Z) k := by
  obtain ⟨u,_,h⟩ := compare_square d e
  have b := OpenRestriction.modification d a
  have c := OpenRestriction.modification e a
  rw [← h]
  exact s.comp (.iso (iso_over b.source c.source b.sourceReduced c.sourceReduced u))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
