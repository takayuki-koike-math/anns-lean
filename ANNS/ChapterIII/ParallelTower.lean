module

public import ANNS.ChapterIII.ParallelControl

/-! # ANNS III.2.71–72. Countable coproducts of locally finite resolutions with arbitrary lengths -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3100000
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

variable {f : ∀ i, P.obj i ⟶ Q.obj i} {W U : Set P.total.space} {V : Set Q.total.space}

variable (t : ∀ i, Tower (f i) ((Q.enter i).val.base ⁻¹' V))

def Family.levels (n : ℕ) : Family ι S where
  obj i := (t i).level n
  proj i := (t i).initial n ≫ Q.proj i

variable [Countable ι]

def Family.tower (ha : AnalyticSubset Q.total V) (hd : Dense Vᶜ) :
    Tower (P.map Q f) V where
  level n := (P.levels Q t n).total
  initial n := (P.levels Q t n).map Q (fun i => (t i).initial n)
  edge n := (P.levels Q t (n+1)).map (P.levels Q t n) (fun i => (t i).edge n)
  tail n := P.map (P.levels Q t n) (fun i => (t i).tail n)
  start := by
    apply Family.over
    intro i
    rw [preimage_empty]
    exact (t i).start
  next n := by
    rw [Family.map_comp]
    exact congrArg ((P.levels Q t (n+1)).map Q) (funext fun i => (t i).next n)
  stage n := by
    choose B hb b using fun i => centre (t i) n
    refine Or.inr ⟨(P.levels Q t n).assemble B, Family.stage_assemble _ _ _ b,?_⟩
    apply Family.subset
    intro i
    rw [Family.slice,Family.pull]
    exact hb i
  compatible n := by
    rw [Family.map_comp]
    exact congrArg (P.map (P.levels Q t n)) (funext fun i => (t i).compatible n)
  factor n := by
    rw [Family.map_comp]
    exact congrArg (P.map Q) (funext fun i => (t i).factor n)
  finite K hk := by
    filter_upwards [P.uniform Q t ha hd hk] with n hn
    choose B hb ht he using hn
    refine ⟨(P.levels Q t n).assemble B,?_,?_,?_⟩
    · apply Family.subset
      intro i
      rw [Family.slice,Family.pull]
      exact hb i
    · apply Family.over
      intro i
      rw [Family.slice]
      exact ht i
    apply Family.over
    intro i
    rw [Family.slice]
    exact he i

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
