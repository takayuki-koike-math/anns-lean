module

public import ANNS.ChapterIII.LocalBlowSurface
public import ANNS.ChapterIII.NaturalCounterexample
public import ANNS.ChapterIII.ResolutionPrefixFinite

/-! # ANNS III.2.71–72. A strict distinction between local finiteness and natural-number order -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 840000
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
open ANNS.ChapterIII.Coherence
open StrictBlowup RegularCenter

attribute [local instance] Parallel.Family.open_enter
variable {F : Parallel.Family ι R}
open Monomial Monomial.LocalCrossing Monomial.Depth
open ANNS.ChapterIII.ComplexTangent
open Atlas ChartModel LocalCoordinates
variable {c : T ⟶ S} {y : T.space}
variable {D : ι → Set R.space} {a : Finset ι}
variable {s : Finset (Fin n)} {f : H n → H n}
open NaturalTower NaturalTower.Sheets
variable {φ : ℂ → ℂ} {z : H 3} {p : (surface φ).space}

/-- Global finite factorizations are also impossible on this example. -/
theorem no_finite (u : ∀ t, AnalyticAt ℂ φ t) (e : φ 0 ≠ 0)
    (v : ∀ j, ∃ c, c ≠ 0 ∧ HighZero φ c j) (f : T ⟶ surface φ)
    (h : IsComplexManifold T) (n : ℕ) : ¬ Steps f (singular (surface φ)) n := by
  intro b
  obtain ⟨t,_⟩ := Prefix.of_steps b
  exact obstruction u e v f h ⟨t⟩

/-- A specific reduced surface has a single smoothing, finite on
relatively compact opens, while no smoothing of this same surface can
be ordered as an ANNS tower indexed by the natural numbers. -/
theorem strict_difference :
    ∃ R : LocRingSpC, IsComplexSpace R ∧ Reduced R ∧
      IsConnected (singular R) ∧ ¬ IsCompact (singular R) ∧
      (∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π) ∧
      ∀ (T : LocRingSpC) (ρ : T ⟶ R), IsComplexManifold T →
        ¬ Nonempty (Tower ρ (singular R)) := by
  obtain ⟨φ,u,e,v⟩ := entire_exists
  exact ⟨surface φ,surface_complex u,surface_reduced u,singular_connected u,
    singular_noncompact u,surface_smoothing u e,fun _ ρ => obstruction u e v ρ⟩

theorem locally_finite_not_tower :
    ∃ (R G : LocRingSpC) (π : G ⟶ R), IsComplexManifold G ∧ Over π (singular R) ∧
      OnOpens π (singular R) ∧ ¬ Nonempty (Tower π (singular R)) := by
  obtain ⟨R,_,_,_,_,⟨G,π,a⟩,v⟩ := strict_difference
  exact ⟨R,G,π,a.smooth,a.modification,a.factored.on_opens,v G π a.smooth⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
