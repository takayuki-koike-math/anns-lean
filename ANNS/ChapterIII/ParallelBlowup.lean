module

public import ANNS.ChapterIII.ParallelUnit

/-! # ANNS III.2.71–72. The universal property of a simultaneous blow-up -/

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

theorem Family.local_lift (h : ∀ i, BlowsUp (extendIdeal (Q.enter i) I) (f i))
    (g : T ⟶ Q.total) (k : IsComplexSpace T)
    (a : Modules.Invertible (extendIdeal g I).asModule) (x : T.space) :
    LocalLift (P.map Q f) g x := by
  obtain ⟨i,p,hp⟩ := Q.covered (g.val.base x)
  obtain ⟨D⟩ := P.square Q f i
  let u := inclusion T (overlap g (Q.enter i))
  obtain ⟨v,hv,_⟩ := D.lift_on (h i) g k a u (fun z => z.property)
  exact ⟨_,u,v,OpenLift.incl_open _ _,⟨⟨x,⟨p,hp⟩⟩,rfl⟩,hv⟩

theorem Family.blowup (m : Over (P.map Q f) I.support)
    (h : ∀ i, BlowsUp (extendIdeal (Q.enter i) I) (f i)) :
    BlowsUp I (P.map Q f) :=
  ⟨m.source,m.target,P.map_invertible Q f h,
    fun g k a => lift_global m g k a (P.local_lift Q f h g k a)⟩

theorem Family.stage [Countable ι]
    (h : ∀ i, Stage (f i) ((Q.enter i).val.base ⁻¹' V)) :
    Stage (P.map Q f) V := by
  have m := P.over Q f (V := V) fun i => (h i).over
  refine .universal m (Q.smooth m.target fun i => (h i).smooth) (P.blowup Q f ?_ ?_)
  · rw [support_vanishing m.analytic]
    exact m
  intro i
  rw [IdentityGluing.vanishing_pull]
  exact RegularCenter.universal (h i)

theorem Family.stage_assemble [Countable ι] {D : ∀ i, Set (Q.obj i).space}
    (h : ∀ i, Stage (f i) (D i)) : Stage (P.map Q f) (Q.assemble D) := by
  apply P.stage
  intro i
  rw [Q.slice]
  exact h i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
