module

public import ANNS.ChapterIII.SyncHead
public import ANNS.ChapterIII.MarkedFixedExtensionContact

/-! # ANNS III.2.71–72. Ordered tails and contact resolution at the first label -/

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
variable {Y₁ Y₂ : Set R.space} {X₀ X₁ : Set S.space}
    {r₁ : Route τ l} {s₁ : Route θ m}
    {α₁ : List (Set T.space)} {β₁ : List (Set L.space)}

namespace OrderedBoundary

theorem prepend [Fintype ι] (u : Boundary (augmented Z ℱ)) (p : Γ.Fixed Z)
    (l : Γ.Labels ℱ) (v : Listing w) : OrderedBoundary Γ (Z :: w.map ℱ) := by
  refine ⟨Option ι,inferInstance,_,_,u,?_,v.option,?_⟩
  · rintro (_|i)
    · exact p
    exact l i
  rw [List.map_cons,List.map_map]
  rfl

theorem tail (u : OrderedBoundary Γ (Z :: α)) : OrderedBoundary Γ α := by
  obtain ⟨ι,t,F,v,d,_,l,y,rfl⟩ := u.split
  exact ⟨ι,t,F,v,d.forget,l,y,rfl⟩

theorem label (u : OrderedBoundary Γ (Z :: α)) : FixedLabel Γ Z (covered α) := by
  obtain ⟨ι,t,F,v,d,p,l,y,rfl⟩ := u.split
  exact ⟨ι,t,F,d,p,l,(y.covered_eq _).symm⟩

theorem suffix (u : OrderedBoundary Γ (α ++ γ)) : OrderedBoundary Γ γ := by
  induction α with
  | nil => exact u
  | cons _ _ ih => exact ih u.tail

theorem initial (u : OrderedBoundary Γ (α ++ γ)) : OrderedBoundary Γ α :=
  u.swap.suffix

end OrderedBoundary

theorem ContactRun.solve (c : Contact h A n M)
    (b : OrderedBoundary Γ (M.ideal.support :: α))
    (sol : P₁.AtOrder d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (e : Γ.Generated) (j : Γ.Keeps A) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      ContactRun P₁ n α M A r ∧
        History Γ h (M.ideal.support ∪ covered α) K r := by
  obtain ⟨ι,t,F,w,u,p,l,v,rfl⟩ := b.split
  exact ContactRun.of_listing c u v sol hd hc e
    (Comparisons.Keeps.of_support p h c.toSimpleEquation) j l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
