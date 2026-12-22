module

public import ANNS.ChapterIII.SyncSeparateMatch

/-! # ANNS III.2.71–72. Reduction of maximal order to the case of local transverse axes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1770000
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
variable {P₀ P₃ : Method} {d₀ : Dimension.Value}

theorem separate_solve (sol : P₁.AtOrder d) (aux : P₀.AtAxes ↑(d+1)) (n m : ℕ) :
    ∀ {R : LocRingSpC} {Γ : Comparisons R} {α γ : List (Set R.space)}
      {A : FiniteIdeal R} {K : Set R.space}, Γ.Generated → ∀ p : OrderedBoundary Γ (α ++ γ),
      OrderedAxes Γ γ A n → Γ.Keeps A → (∀ x, localDim R x ≤ ↑(d+1)) → IsCompact K →
      α.length = m →
      ∃ (T : LocRingSpC) (π : T ⟶ R) (k : ℕ) (r : Route π k),
        SeparateRun P₁ P₀ n α γ A r ∧ History Γ p.manifold (covered (α ++ γ)) K r := by
  induction m with
  | zero =>
    intro R Γ α γ A K e p v f hd hc h
    obtain rfl := List.eq_nil_of_length_eq_zero h
    obtain ⟨T,π,k,r,t,x⟩ := aux.solve e v f hd hc
    exact ⟨T,π,k,r,.done t,x⟩
  | succ m ih =>
    rintro R Γ (_|⟨Z,α⟩) γ A K e p v f hd hc h
    · simp at h
    simp only [List.length_cons,Nat.succ.injEq] at h
    obtain ⟨T,π,k,r,D,u,x⟩ := JointRun.solve (α := α ++ γ) p sol hd hc e f n
    obtain ⟨b,w⟩ := u.next x e p v
    obtain ⟨N,τ,l,t,z,y⟩ := ih (x.generated e) b w (x.keeps e f u.follow)
      (x.bound hd) (x.compact hc) (by rw [List.length_map,h])
    exact ⟨N,τ ≫ π,k+l,r.comp t,.next p.tail.closed u z,u.resume x e p y z.ends⟩

theorem separate_max (sol : P₁.AtOrder d) (aux : P₀.AtAxes ↑(d+1)) :
    (separate P₁ P₀).AtMax ↑(d+1) := by
  constructor
  intro R Γ α A K n e p f hd hc hn v
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ n =>
    have b : OrderedBoundary Γ (α ++ []) := by rwa [List.append_nil]
    obtain ⟨T,π,k,r,x,y⟩ := separate_solve sol aux n _ e b
      (OrderedAxes.initial Γ p.manifold v) f hd hc rfl
    change History Γ p.manifold (covered (α ++ [])) K r at y
    rw [List.append_nil] at y
    exact ⟨T,π,k,r,⟨p.manifold,x.ends,x⟩,y⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
