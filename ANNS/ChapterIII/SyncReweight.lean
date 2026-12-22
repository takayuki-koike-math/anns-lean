module

public import ANNS.ChapterIII.SyncFactor

/-! # ANNS III.2.71–72. Comparison of the exceptional contributions at equal and unequal stages -/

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
variable {α : List (Set R.space)} {β : List (Set S.space)}
    {γ : List (Set T.space)} {δ : List (Set L.space)}
variable {Γ : Comparisons R} {Δ : Comparisons S}
    {h : IsComplexManifold R} {y : IsComplexManifold S}
variable {P₁ P₂ : Method}
variable {A₁ M₁ : FiniteIdeal T} {B₁ H₂ : FiniteIdeal L}
    {A₂ : FiniteIdeal R} {B₂ : FiniteIdeal S} {d₁ d₂ : ℕ} {δ₀ : Dimension.Value}

theorem Together.factor (x : Together a r s) (p : a.Generated)
    (w : a.Keeps M H₁) (v : Factor h r M n d M₁) (u : Factor y s H₁ n d H₂) :
    (a.carry π ρ).Keeps M₁ H₂ := by
  unfold Factor at v u
  by_cases f : d ≤ n
  · rw [ite_eq_left f] at v u
    exact x.keeps p h y w v u
  rw [ite_eq_right f] at v u
  subst M₁ H₂
  exact Pairs.Keeps.mul (w.pull p π s) (Pairs.Keeps.pow (x.product p h y) _)

theorem Detached.factor_left (x : Detached a r) (p : a.Generated)
    (w : a.Keeps M H₁) (v : Factor h r M n d M₁) : (a.left π).Keeps M₁ H₁ := by
  unfold Factor at v
  split at v
  · exact x.keeps_left p h w v
  subst M₁
  have t : (a.left π).Keeps (M.pull π * (r.exceptionalProduct h)^(d-n))
      (H₁ * (1 : FiniteIdeal S)^(d-n)) :=
    Pairs.Keeps.mul (w.left p π) (Pairs.Keeps.pow (x.product_left p h) _)
  rw [one_pow,mul_one] at t
  exact fun {_ _ _} _ _ l => t l

theorem Detached.factor_right (x : Detached a.flip s) (p : a.Generated)
    (w : a.Keeps M H₁) (v : Factor y s H₁ n d H₂) : (a.right ρ).Keeps M H₂ := by
  unfold Factor at v
  split at v
  · exact x.keeps_right p y w v
  subst H₂
  have t : (a.right ρ).Keeps (M * (1 : FiniteIdeal R)^(d-n))
      (H₁.pull ρ * (s.exceptionalProduct y)^(d-n)) :=
    Pairs.Keeps.mul (w.right p s) (Pairs.Keeps.pow (Detached.product_right x p y) _)
  rw [one_pow,mul_one] at t
  exact fun {_ _ _} _ _ l => t l

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
