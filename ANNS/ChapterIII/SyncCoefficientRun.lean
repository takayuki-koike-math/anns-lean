module

public import ANNS.ChapterIII.SyncWhole

/-! # ANNS III.2.71–72. Comparison of the initial Cartier blowup and the following slice call -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1670000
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
variable {M A C : FiniteIdeal R} {B D H₁ : FiniteIdeal S}
    {M₁ A₁ C₁ : FiniteIdeal T} {B₁ D₁ H₂ : FiniteIdeal L}
    {i : G ⟶ R} {j : G ⟶ S} {l₁ : J ⟶ M.ideal.object} {l₂ : J ⟶ H₁.ideal.object}
    {f : M.ideal.object ⟶ P} {g : H₁.ideal.object ⟶ Q}
    {h : IsComplexManifold R} {h₁ : IsComplexManifold S}
variable {x : SliceData R P} {y : SliceData S Q}
    {x₁ : SliceData T U} {y₁ : SliceData L V}
attribute [local instance] SliceData.immersion
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {ι σ : Type} {ℱ : ι → Set R.space} {ℋ : σ → Set S.space}
    {Γ : Comparisons R} {Δ : Comparisons S} {P₁ P₂ : Method}
open Nat (factorial factorial_pos)
open Dimension
open scoped ENat
variable {w : List ι} {z₀ : List σ} {γ : List (Set R.space)} {δ : List (Set S.space)}
    {Z₀ : Set R.space} {W₀ : Set S.space} {M₀ C₀ : FiniteIdeal R} {H₀ D₀ : FiniteIdeal S}

/-- The first center removes the components of the equation contained in
the marked locus, including the possibility of an empty center. -/
inductive CoefficientRun (P₁ : Method) (n : ℕ) : {R T : LocRingSpC} → {π : T ⟶ R} →
    {k : ℕ} → List (Set R.space) → FiniteIdeal R → FiniteIdeal R → FiniteIdeal R →
      Route π k → Prop
  | make {R T N : LocRingSpC} {π : T ⟶ R} {τ : N ⟶ T} {k : ℕ}
      {α : List (Set R.space)} {M A C : FiniteIdeal R} {t : Route τ k}
      (c : CoefficientTransform A n M C)
      (b : Stage π (whole M.ideal.support (locus A.ideal (n+1))))
      (v : AlongCenter A.ideal (whole M.ideal.support (locus A.ideal (n+1))) (n+1))
      (z : ClosedRow (R := R) α)
      (u : SliceCall P₁ (M.up b (c.along_contact v))
        (C.up b (c.along_coefficient b.smooth v)) (record (.blow b) α) (factorial (n+1)) t)
      (f : t.Ends (A.up b v) (n+1) ∅) :
      CoefficientRun P₁ n α M A C ((Route.blow b).comp t)

namespace CoefficientRun

theorem ends (u : CoefficientRun P₁ n α M A C r) : r.Ends A (n+1) ∅ := by
  cases u with
  | make _ b v _ _ f => exact ends_comp (Route.blow_follow b v) f

theorem compare (u : CoefficientRun P₁ n α M A C r)
    (v : CoefficientRun P₂ n β H₁ B D s) (g : P₁.Agrees P₂) (p : Mutual a)
    (x : a.Keeps M H₁) (y : a.Keeps A B) (z : a.Keeps C D) (q : Rows a α β) :
    Together a r s := by
  cases u with
  | make c b f l w _ =>
    cases v with
    | make c₁ b₁ f₁ l₁ w₁ _ =>
      have e : Together a (.blow b) (.blow b₁) :=
        .blow b b₁ (Pairs.Fixed.whole x.support (y.order _))
      have h := c.manifold
      have j := c₁.manifold
      refine .comp e (w.compare w₁ g (p.carry h j e) (RegularCenter.manifold h b)
        (RegularCenter.manifold j b₁) (factorial_pos _) ?_ ?_ (e.rows p.forward j q l l₁))
      · exact e.keeps p.forward h j x (Route.blow_follow b (c.along_contact f))
          (Route.blow_follow b₁ (c₁.along_contact f₁))
      exact e.keeps p.forward h j z (Route.blow_follow b (c.along_coefficient b.smooth f))
        (Route.blow_follow b₁ (c₁.along_coefficient b₁.smooth f₁))

end CoefficientRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
