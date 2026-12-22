module

public import ANNS.ChapterIII.ParallelArrows

/-! # ANNS III.2.71–72. Pairwise disjoint open and closed summands from the topological coproduct -/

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

theorem assignment (X : ι → LocRingSpC) :
    ∃ f : sumSpace X → ι, ∀ i (x : (X i).space), f ((leg X i).base x) = i := by
  let _ : TopologicalSpace ι := ⊥
  let F := diagram X ⋙ LocallyRingedSpace.forgetToSheafedSpace
  let U := SheafedSpace.forget CommRingCat.{0}
  let c : Cocone (F ⋙ U) :=
    ⟨TopCat.of ι,Discrete.natTrans fun i =>
      TopCat.ofHom ⟨fun _ => i.as,continuous_const⟩⟩
  let h := isColimitOfPreserves U (colimit.isColimit F)
  refine ⟨h.desc c,fun i x => ?_⟩
  exact ConcreteCategory.congr_hom (h.fac c (Discrete.mk i)) x

def Family.index : P.total.space → ι := (assignment P.obj).choose

theorem Family.index_enter (i : ι) (x : (P.obj i).space) :
    P.index ((P.enter i).val.base x) = i := (assignment P.obj).choose_spec i x

theorem Family.mem_range (i : ι) (x : P.total.space) :
    x ∈ range (P.enter i).val.base ↔ P.index x = i := by
  constructor
  · rintro ⟨p,rfl⟩
    exact P.index_enter i p
  obtain ⟨j,p,rfl⟩ := P.covered x
  rw [P.index_enter]
  rintro rfl
  exact mem_range_self _

theorem Family.index_map (f : ∀ i, P.obj i ⟶ Q.obj i) (x : P.total.space) :
    Q.index ((P.map Q f).val.base x) = P.index x := by
  obtain ⟨i,p,rfl⟩ := P.covered x
  rw [P.map_point,Q.index_enter,P.index_enter]

theorem Family.square (f : ∀ i, P.obj i ⟶ Q.obj i) (i : ι) :
    Nonempty (IdentityGluing.Square (Q.enter i) (f i) (P.map Q f)) := by
  refine ⟨P.enter i,P.open_enter i,P.enter_map Q f i,?_⟩
  ext x
  rw [mem_preimage,P.mem_range,Q.mem_range,P.index_map]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
