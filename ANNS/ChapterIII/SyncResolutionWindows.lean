module

public import ANNS.ChapterIII.SyncSelected

/-! # ANNS III.2.71–72. Finite histories over a countable exhaustion -/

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

namespace Windows

variable (D : CompactExhaustion R.space)

def compact (n : ℕ) : Compacts R.space := ⟨D n,D.isCompact n⟩

def region (n : ℕ) : Opens R.space := ⟨interior (D n),isOpen_interior⟩

def incl (n : ℕ) := inclusion R (region D n)

instance opened (n : ℕ) : LocallyRingedSpace.IsOpenImmersion (incl D n).val :=
  OpenLift.incl_open _ _

theorem image (n : ℕ) : range (incl D n).val.base = interior (D n) :=
  OpenLift.incl_range _ _

theorem small (n : ℕ) : range (incl D n).val.base ⊆ (compact D n : Set R.space) :=
  (image D n).le.trans interior_subset

theorem growing (h : n ≤ m) : D n ⊆ D m := by
  induction h with
  | refl => exact Subset.rfl
  | @step l _ ih => exact ih.trans ((D.subset_interior_succ l).trans interior_subset)

theorem mono (h : n ≤ m) : range (incl D n).val.base ⊆ range (incl D m).val.base := by
  rw [image,image]
  exact interior_mono (growing D h)

theorem cover (a : IsCompact K) : ∃ n, K ⊆ range (incl D n).val.base := by
  obtain ⟨n,h⟩ := D.exists_superset_of_isCompact a
  exact ⟨n+1,(h.trans (D.subset_interior_succ n)).trans (image D _).ge⟩

theorem point (x : R.space) : ∃ n, x ∈ range (incl D n).val.base := by
  obtain ⟨n,v⟩ := cover D (isCompact_singleton (x := x))
  exact ⟨n,v (mem_singleton _)⟩

variable (a : ResolutionAtlas π)

def path (n : ℕ) := a.seq (compact D n)

abbrev Dates (n : ℕ) := Dated (events (path D a n).route)

def Aligned (n : ℕ) (x : Dates D a n) (y : Dates D a (n+1)) : Prop :=
  List.Forall₂ (Labels.Aligned (Event.Agrees (SharedOpen.diagonal (incl D n))))
    (Event.selected (incl D n) x.list) (Event.selected (incl D n) y.list)

theorem extend (n : ℕ) (x : Dates D a n) :
    ∃ y : Dates D a (n+1), Aligned D a n x y :=
  x.next (a.compatible _ _ _ (small D n) ((small D n).trans (growing D (Nat.le_succ _))))

def dates : ∀ n, Dates D a n :=
  Nat.rec (Classical.choice (Dated.start _)) fun n x => (extend D a n x).choose

theorem successor (n : ℕ) : Aligned D a n (dates D a n) (dates D a (n+1)) :=
  (extend D a n (dates D a n)).choose_spec

end Windows

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
