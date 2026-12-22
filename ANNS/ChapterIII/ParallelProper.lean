module

public import ANNS.ChapterIII.ParallelSimple

/-! # ANNS III.2.71–72. Surjectivity and properness of the sum of proper maps -/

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

theorem Family.onto (h : ∀ i, Function.Surjective (f i).val.base) :
    Function.Surjective (P.map Q f).val.base := by
  intro y
  obtain ⟨i,z,rfl⟩ := Q.covered y
  obtain ⟨x,rfl⟩ := h i z
  exact ⟨_,P.map_point Q f i x⟩

theorem Family.proper (h : IsComplexSpace Q.total)
    (a : ∀ i, IsProperMap (f i).val.base) : IsProperMap (P.map Q f).val.base := by
  let _ := h.hausdorff
  let _ := remark_2_30 h
  refine (isProperMap_iff_isCompact_preimage (X := P.total.space) (Y := Q.total.space)).mpr
    ⟨(P.map Q f).val.base.hom.continuous,fun K hk => ?_⟩
  apply P.compact_of_slices (Q.compact_indices hk)
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,hx,P.index_map Q f x⟩
  intro i _
  rw [P.pull]
  exact (a i).isCompact_preimage (Q.compact_slice hk i)

theorem Family.injective (h : ∀ i, Function.Injective (f i).val.base) :
    Function.Injective (P.map Q f).val.base := by
  intro x y he
  obtain ⟨i,p,rfl⟩ := P.covered x
  obtain ⟨j,q,rfl⟩ := P.covered y
  rw [P.map_point,P.map_point] at he
  have e := congrArg Q.index he
  rw [Q.index_enter,Q.index_enter] at e
  subst j
  rw [h i ((embedding (Q.enter i)).injective he)]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Parallel
