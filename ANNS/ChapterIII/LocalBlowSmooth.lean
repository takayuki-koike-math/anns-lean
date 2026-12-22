module

public import ANNS.ChapterIII.LocalBlowDirected

/-! # ANNS III.2.71–72. A single smooth modification from compatible restrictions of final maps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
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

theorem Restricts.smooth (a : Restricts π P₀) (c : Covers P₀)
    (h : IsComplexSpace G) (g : ∀ j, IsComplexManifold (P₀ j).top) :
    IsComplexManifold G := by
  apply (manifold_iff_nonSingular h).mpr
  intro x
  obtain ⟨k,D,p,rfl⟩ := a.cover c x
  obtain ⟨n,t⟩ := (g k).chart p
  exact ⟨n,t.open_image D.lift⟩

variable {F : ι → Chart (singular R)}

theorem Compatible.smoothing [Nonempty ι] (a : Compatible F)
    (h : IsComplexSpace R) (hr : Reduced R) (c : Covers F)
    (b : ∀ j, Smoothing (F j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π ∧ Restricts π F := by
  obtain ⟨G,π,t,d⟩ := a.centers h hr c (SingularLocus.analytic h) (singular_smooth_off R) (by
    intro j
    rw [SingularLocus.preimage_open]
    exact (b j).factored)
  exact ⟨G,π,⟨t,d.smooth c t.modification.source fun j => (b j).smooth⟩,d⟩

theorem Compatible.finite_smoothing [Nonempty ι] (a : Compatible F)
    (h : IsComplexSpace R) (hr : Reduced R) (c : Covers F)
    (g : ∀ j, IsComplexManifold (F j).top)
    (s : ∀ j, ∃ n, Steps (F j).proj (singular (F j).base) n) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Smoothing π ∧ Restricts π F := by
  apply a.smoothing h hr c
  intro j
  obtain ⟨n,t⟩ := s j
  have u := (F j).proper
  rw [SingularLocus.preimage_open] at u
  exact ⟨.finite u t,g j⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
