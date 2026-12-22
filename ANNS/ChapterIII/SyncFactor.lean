module

public import ANNS.ChapterIII.SyncSupported

/-! # ANNS III.2.71–72. Tracking the invertible factor in a residual order reduction -/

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

/-- Update of the monomial factor if the residual factor is being
transformed with weight d and the entire ideal with weight n. -/
def Factor (h : IsComplexManifold R) (r : Route π k) (M : FiniteIdeal R) (n d : ℕ)
    (M₁ : FiniteIdeal T) : Prop :=
  if d ≤ n then r.Follow M (n-d) M₁
  else M₁ = M.pull π * (r.exceptionalProduct h)^(d-n)

theorem factor_exists (u : ResidualBound (M*A) n A d) (h : IsComplexManifold R)
    (f : r.Follow (M*A) n C) (v : r.Follow A d A₁) :
    ∃ M₁, Factor h r M n d M₁ ∧ C = M₁*A₁ := by
  unfold Factor
  by_cases b : d ≤ n
  · simp only [ite_eq_left b]
    exact u.split_le h f v b
  simp only [ite_eq_right b]
  exact ⟨_,rfl,v.factor_lower h (le_of_not_ge b) f⟩

theorem Factor.invertible (v : Factor h r M n d M₁) (p : Modules.Invertible M.ideal.asModule) :
    Modules.Invertible M₁.ideal.asModule := by
  unfold Factor at v
  split at v
  · exact v.invertible h p
  subst M₁
  exact FiniteIdeal.mul_invertible ((r.zero M).invertible h p)
    (FiniteIdeal.pow_invertible (r.exceptional_line h) _)

theorem Factor.support (v : Factor h r M n d M₁) (p : M.ideal.support ⊆ Z) :
    M₁.ideal.support ⊆ r.boundary h Z := by
  unfold Factor at v
  split at v
  · exact ((v.support_sub h).trans (preimage_mono p)).trans subset_union_left
  subst M₁
  rw [FiniteIdeal.support_mul,FiniteIdeal.support_pull]
  exact union_subset_union (preimage_mono p) (FiniteIdeal.support_pow_sub _ _)

theorem Factor.invariant (v : Factor h r M n d M₁) (p : r.Invariant Γ)
    (g : Γ.Generated) (x : Γ.Keeps M) : (Γ.carry π).Keeps M₁ := by
  unfold Factor at v
  split at v
  · exact Route.Invariant.keeps p g h x v
  subst M₁
  exact Comparisons.Keeps.mul (x.pull g r)
    (Comparisons.Keeps.pow (Route.Invariant.exceptional p g h) _)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
