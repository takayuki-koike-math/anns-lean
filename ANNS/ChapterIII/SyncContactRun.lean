module

public import ANNS.ChapterIII.SyncCoefficientSolve

/-! # ANNS III.2.71–72. Resolution with a prescribed transverse contact and comparison of two such runs -/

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

def ContactRun (P₁ : Method) (n : ℕ) (α : List (Set R.space)) (M A : FiniteIdeal R)
    (r : Route π k) : Prop :=
  ∃ h : IsComplexManifold R, Contact h A n M ∧
    CoefficientRun P₁ n α M A (A.coefficient h n) r

namespace ContactRun

theorem ends (u : ContactRun P₁ n α M A r) : r.Ends A (n+1) ∅ := by
  obtain ⟨_,_,c⟩ := u
  exact c.ends

theorem compare (u : ContactRun P₁ n α M A r) (v : ContactRun P₂ n β H₁ B s)
    (g : P₁.Agrees P₂) (p : Mutual a) (m : a.Fixed M.ideal.support H₁.ideal.support)
    (y : a.Keeps A B) (q : Rows a α β) : Together a r s := by
  obtain ⟨h,c,t⟩ := u
  obtain ⟨j,f,w⟩ := v
  exact t.compare w g p (Pairs.Keeps.equations m h j c.toSimpleEquation f.toSimpleEquation)
    y (y.coefficient h j n) q

theorem of_listing [Fintype ι] (c : Contact h A n M)
    (u : Boundary (augmented M.ideal.support ℱ)) (v : Listing w)
    (sol : P₁.AtOrder d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K)
    (e : Γ.Generated) (m : Γ.Keeps M) (j : Γ.Keeps A) (l : Γ.Labels ℱ) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
      ContactRun P₁ n (w.map ℱ) M A r ∧
        History Γ h (M.ideal.support ∪ covered (w.map ℱ)) K r := by
  obtain ⟨T,π,k,r,x,y⟩ := CoefficientRun.solve (CoefficientTransform.start c) u v
    sol hd hc e m (j.coefficient h n) l
  exact ⟨T,π,k,r,⟨h,c,x⟩,y⟩

end ContactRun

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
