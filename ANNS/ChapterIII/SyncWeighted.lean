module

public import ANNS.ChapterIII.SyncChoice

/-! # ANNS III.2.71–72. Ordered weighted boundaries on two different open charts -/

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
open Threshold
variable {w : List ι} {z : List σ} {I J : Finset ι} {I₁ J₁ : Finset σ}
    {e : ι → ℕ} {b : σ → ℕ} {μ : Faces ι} {ν : Faces σ}
    {p N₀ : ℕ} {B₀ : σ → Set S.space}

/-- The two lists can be aligned in order so that corresponding
labels have the same exponent and the same restriction. A label
occurring on only one side has empty restriction. -/
def Weighted (a : Pairs R S) (F : ι → Set R.space) (e : ι → ℕ) (w : List ι)
    (B₀ : σ → Set S.space) (b : σ → ℕ) (z : List σ) : Prop :=
  Weave (fun i j => a.Fixed (F i) (B₀ j) ∧ e i = b j)
    (fun i => a.Fixed (F i) ∅) (fun j => a.Fixed ∅ (B₀ j)) w z

def Subsets (a : Pairs R S) (F : ι → Set R.space) (e : ι → ℕ) (w : List ι)
    (B₀ : σ → Set S.space) (b : σ → ℕ) (z : List σ) (I : Finset ι) (J₁ : Finset σ) : Prop :=
  Weave.Lift (fun i j => a.Fixed (F i) (B₀ j) ∧ e i = b j)
    (fun i => a.Fixed (F i) ∅) (fun j => a.Fixed ∅ (B₀ j)) I J₁ w z

theorem Weighted.flip (v : Weighted a F e w B₀ b z) : Weighted a.flip B₀ b z F e w := by
  unfold Weighted at *
  exact v.flip.mono (fun _ _ t => ⟨Pairs.Fixed.flip t.1,t.2.symm⟩)
    (fun _ t => t.flip) (fun _ t => t.flip)

theorem Subsets.flip (v : Subsets a F e w B₀ b z I I₁) :
    Subsets a.flip B₀ b z F e w I₁ I := by
  unfold Subsets Weave.Lift at *
  exact v.flip.mono (fun _ _ t => ⟨⟨Pairs.Fixed.flip t.1.1,t.1.2.symm⟩,t.2.symm⟩)
    (fun _ t => ⟨Pairs.Fixed.flip t.1,t.2⟩) (fun _ t => ⟨Pairs.Fixed.flip t.1,t.2⟩)

theorem Subsets.strata (v : Subsets a F e w B₀ b z I I₁) (d : Listing w) (c : Listing z) :
    a.Fixed (Monomial.stratum F I) (Monomial.stratum B₀ I₁) := by
  intro G i j _ _ t
  ext x
  unfold Subsets at v
  exact v.all (A₀ := fun l => i.val.base x ∈ F l) (B₁ := fun r => j.val.base x ∈ B₀ r)
    d c (fun _ _ p => Set.ext_iff.mp (p.1 t) x)

theorem Pairs.Fixed.meets (v : a.Fixed Z W) (h : ¬ a.Fixed Z ∅) : W.Nonempty := by
  by_contra t
  rw [Set.not_nonempty_iff_eq_empty.mp t] at v
  exact h v

theorem present (t : ¬ a.Fixed (Monomial.stratum F I) ∅) :
    ∀ i, a.Fixed (F i) ∅ → i ∉ I := by
  intro i g u
  exact t (g.disjoint (K := Monomial.stratum F I) (fun _ h => h i u))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
