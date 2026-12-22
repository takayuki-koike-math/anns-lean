module

public import ANNS.ChapterIII.LocalBlowLog

/-! # ANNS III.2.71–72. Global log modification from a directed cover with compatible finite log resolutions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1170000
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

variable {I : DefiningIdeal R}

theorem Compatible.log [Nonempty ι] (a : Compatible P₀)
    (h : IsComplexSpace R) (hr : Reduced R) (c : Covers P₀)
    (w : AnalyticSubset R W) (z : SmoothOff R W) (e : I.support = W)
    (b : ∀ j, LogModification (extendIdeal (P₀ j).incl I) (P₀ j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification I π ∧ Restricts π P₀ := by
  subst W
  obtain ⟨G,π,t,d⟩ := a.centers h hr c w z (by
    intro j
    rw [← extend_support]
    exact (b j).factored)
  have g := d.smooth c t.modification.source fun j => (b j).smooth
  refine ⟨G,π,⟨t,g,⟨d.invertible c ?_,d.simple a c g ?_⟩⟩,d⟩
  · intro j
    rw [Chart.map,extend_comp]
    exact (b j).principal.invertible
  intro j
  have r := (b j).principal.normal
  rw [extend_support] at r
  exact r

theorem Compatible.log_singular [Nonempty ι] {F : ι → Chart (singular R)}
    (a : Compatible F) (h : IsComplexSpace R) (hr : Reduced R) (c : Covers F)
    (b : ∀ j, LogResolution (singularIdeal (F j).base) (F j).proj) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), LogModification (singularIdeal R) π ∧
      Desingularization π ∧ Restricts π F := by
  obtain ⟨G,π,t,d⟩ := a.log h hr c (SingularLocus.analytic h) (singular_smooth_off R)
    (singular_support h) (by
      intro j
      rw [singular_ideal_pull]
      exact from_log (b j))
  exact ⟨G,π,t,t.resolve,d⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
