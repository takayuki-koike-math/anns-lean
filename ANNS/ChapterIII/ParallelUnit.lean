module

public import ANNS.ChapterIII.ParallelAway

/-! # ANNS III.2.71–72. Padding stages over empty centres and testing invertibility -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
open Modification IdentityGluing Cartier Cartier.Pullback
open ANNS.ChapterIII.Coherence
open StrictBlowup Reduction Crossings
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {R T S L G : LocRingSpC} {ι : Type} {n k : ℕ}
variable {π : T ⟶ R} {Z : Set R.space}

attribute [local instance] Family.open_enter
variable (P : Family ι R) (Q : Family ι S)

variable (f : ∀ i, P.obj i ⟶ Q.obj i) {W U : Set P.total.space} {V : Set Q.total.space}

open Descent
variable {I : DefiningIdeal Q.total}

theorem unit_blowup (h : Over π ∅) : BlowsUp (unitIdeal R) π := by
  refine ⟨h.source,h.target,?_,?_⟩
  · rw [extend_unit]
    exact unit_invertible T
  obtain ⟨e,he⟩ := iso_of_empty h
  intro L g _ _
  rw [← he]
  refine ⟨g ≫ e.inv,by simp,?_⟩
  intro u hu
  rw [← hu,Category.assoc,e.hom_inv_id,Category.comp_id]

theorem empty_stage (h : Over π ∅) : Stage π ∅ :=
  .universal h ⟨h.analytic,fun _ hx => False.elim hx⟩ (unit_blowup h)

theorem Family.invertible {J : DefiningIdeal P.total}
    (h : ∀ i, Modules.Invertible (extendIdeal (P.enter i) J).asModule) :
    Modules.Invertible J.asModule := by
  apply invertible_iff_local.mpr
  intro x
  obtain ⟨i,p,rfl⟩ := P.covered x
  exact generator_from_open (P.enter i) (h i) p

theorem Family.map_invertible
    (h : ∀ i, BlowsUp (extendIdeal (Q.enter i) I) (f i)) :
    Modules.Invertible (extendIdeal (P.map Q f) I).asModule := by
  apply P.invertible
  intro i
  rw [← extend_comp,P.enter_map,extend_comp]
  exact (h i).invertible

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
