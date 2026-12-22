module

public import ANNS.ChapterIII.ParallelProper

/-! # ANNS III.2.71–72. Immersions and isomorphisms off a prescribed set -/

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

theorem Family.open_of_enter (g : P.total ⟶ T) (hg : Function.Injective g.val.base)
    (a : ∀ i, LocallyRingedSpace.IsOpenImmersion (P.enter i ≫ g).val) :
    LocallyRingedSpace.IsOpenImmersion g.val := by
  apply immersion_of_local g hg
  intro x
  obtain ⟨i,p,rfl⟩ := P.covered x
  exact ⟨_,P.enter i,P.open_enter i,mem_range_self p,a i⟩

theorem Family.open_map (a : ∀ i, LocallyRingedSpace.IsOpenImmersion (f i).val) :
    LocallyRingedSpace.IsOpenImmersion (P.map Q f).val := by
  apply P.open_of_enter _ (P.injective Q f fun i => (embedding (f i)).injective)
  intro i
  rw [P.enter_map]
  exact comp_open _ _

theorem Family.range_map : range (P.map Q f).val.base =
    Q.assemble (fun i => range (f i).val.base) := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨i,p,rfl⟩ := P.covered x
    exact mem_iUnion.mpr ⟨i,_,mem_range_self p,(P.map_point Q f i p).symm⟩
  intro h
  obtain ⟨i,z,⟨p,rfl⟩,rfl⟩ := mem_iUnion.mp h
  exact ⟨_,P.map_point Q f i p⟩

theorem Family.away (a : ∀ i, Away (f i) ((Q.enter i).val.base ⁻¹' V)) :
    Away (P.map Q f) V := by
  choose U j hj hr hf using a
  let C : Family ι R := ⟨U,fun i => j i ≫ P.proj i⟩
  refine ⟨_,C.map P j,C.open_map P j hj,?_,?_⟩
  · rw [C.range_map]
    apply P.set_ext
    intro i
    rw [P.slice,P.pull,hr]
    simp only [preimage_compl]
  rw [C.map_comp P Q j f]
  exact C.open_map Q _ hf

theorem Family.over [Countable ι] (a : ∀ i, Over (f i) ((Q.enter i).val.base ⁻¹' V)) :
    Over (P.map Q f) V := by
  have k := Q.complex fun i => (a i).target
  refine ⟨P.complex fun i => (a i).source,k,P.reduced fun i => (a i).sourceReduced,
    Q.reduced fun i => (a i).targetReduced,P.proper Q f k fun i => (a i).proper,
    P.onto Q f fun i => (a i).onto,Q.analytic k fun i => (a i).analytic,?_,
    P.away Q f fun i => (a i).away⟩
  apply P.dense_iff.mpr
  intro i
  rw [P.pull,preimage_compl]
  exact (a i).dense

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
