module

public import ANNS.ChapterIII.LocalBlowStable

/-! # ANNS III.2.71–72. A compatible directed cover from eventual isomorphisms of proper modifications -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

/-- Each transition is an isomorphism over an expanding sequence of
open subsets of the original base. The maps at finite levels need only
factor into finitely many blowups on relatively compact opens. -/
structure Stabilizing (W : Set R.space) where
  space : ℕ → LocRingSpC
  map : ∀ n, space n ⟶ R
  edge : ∀ n, space (n+1) ⟶ space n
  initial : ∀ n, ModificationByCenters (map n) W
  next : ∀ n, map (n+1) = edge n ≫ map n
  region : ℕ → Opens R.space
  increases : Monotone region
  covers : ∀ x, ∃ n, x ∈ region n
  outside : ∀ n, ∃ X, Over (edge n) X ∧ ∀ x ∈ X, (map n).val.base x ∉ region n

namespace Stabilizing

variable (d : Stabilizing W)

theorem chart_exists (n : ℕ) :
    ∃ c : Chart W, c.region = d.region n ∧ Nonempty (Square c.incl c.proj (d.map n)) := by
  let i := inclusion R (d.region n)
  obtain ⟨S,ρ,⟨p⟩⟩ := inverse_image i (d.map n)
  exact ⟨⟨_,S,i,ρ,inferInstance,modification p (d.initial n).modification⟩,
    Opens.ext (OpenLift.incl_range _ _),⟨p⟩⟩

def chart (n : ℕ) : Chart W := (d.chart_exists n).choose

theorem chart_region (n : ℕ) : (d.chart n).region = d.region n :=
  (d.chart_exists n).choose_spec.1

def square (n : ℕ) : Square (d.chart n).incl (d.chart n).proj (d.map n) :=
  (d.chart_exists n).choose_spec.2.some

theorem square_later {n m : ℕ} (v : n ≤ m) :
    Nonempty (Square (d.chart n).incl (d.chart n).proj (d.map m)) := by
  induction m, v using Nat.le_induction with
  | base => exact ⟨d.square n⟩
  | succ k a ih =>
    obtain ⟨X,p,t⟩ := d.outside k
    rw [d.next]
    apply stable_square ih.some p
    intro x hx b
    have e : (d.map k).val.base x ∈ (d.chart n).region := b
    rw [d.chart_region] at e
    exact t _ hx (d.increases a e)

theorem included {n m : ℕ} (v : n ≤ m) : (d.chart n).Included (d.chart m) := by
  apply included_of_squares (d.square_later v).some (d.square m)
  rw [d.chart_region,d.chart_region]
  exact d.increases v

theorem compatible : Compatible d.chart :=
  fun i j => ⟨max i j,d.included (le_max_left _ _),d.included (le_max_right _ _)⟩

theorem cover : Covers d.chart := by
  intro x
  obtain ⟨n,h⟩ := d.covers x
  exact ⟨n,by rwa [d.chart_region]⟩

theorem factored (n : ℕ) :
    Factored (d.chart n).proj ((d.chart n).incl.val.base ⁻¹' W) :=
  (d.initial n).factored.pull (d.square n)

end Stabilizing

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
