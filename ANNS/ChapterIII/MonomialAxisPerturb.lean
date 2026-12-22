module

public import ANNS.ChapterIII.MonomialAxisIntersection

/-! # ANNS III.2.71–72. Varying one coordinate while staying on all other coordinate hyperplanes -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open Adapted OpenRestriction
open StrictBlowup.Product
attribute [local instance] Form.immersion IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ L}


open RegularCenter
variable {ι σ : Type} {D : ι → Set R.space} {C : Finset ι}

attribute [local instance] Axes.immersion

theorem move_one (q : Ω) {W : Set Ω} (ho : IsOpen W) (hq : q ∈ W) (i : Fin m) :
    ∃ z ∈ W, z.val i ≠ 0 ∧ ∀ j, j ≠ i → z.val j = q.val j := by
  let g := fun a : ℂ => Function.update q.val i a
  have hg : Continuous g :=
    (continuous_update i).comp ((continuous_const (y := q.val)).prodMk continuous_id)
  have hw := Ω.isOpen.isOpenMap_subtypeVal W ho
  have hp : q.val i ∈ g ⁻¹' (Subtype.val '' W) :=
    ⟨q,hq,(Function.update_eq_self i q.val).symm⟩
  obtain ⟨a,⟨z,hz,he⟩,ha⟩ :=
    (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ (hw.preimage hg) ⟨_,hp⟩
  refine ⟨z,hz,?_,?_⟩
  · rw [he,show g a i = a from Function.update_self ..]
    exact ha
  intro j hj
  rw [he]
  exact Function.update_of_ne hj _ _

def plane (Ω : Opens (H m)) (i : Fin m) : Set (model Ω).space :=
  {z : Ω | z.val i = 0}

theorem closed_plane (Ω : Opens (H m)) (i : Fin m) : IsClosed (plane Ω i) :=
  isClosed_eq ((continuous_apply i).comp continuous_subtypeVal) continuous_const

theorem dense_plane_compl (Ω : Opens (H m)) (i : Fin m) : Dense (plane Ω i)ᶜ := by
  intro q
  rw [mem_closure_iff]
  intro W ho hq
  obtain ⟨z,hz,he,_⟩ := move_one (Ω := Ω) q ho hq i
  exact ⟨z,hz,he⟩

theorem plane_closure (Ω : Opens (H m)) {i j : Fin m} (hne : i ≠ j) :
    closure (plane Ω i \ plane Ω j) = plane Ω i := by
  refine Set.Subset.antisymm (closure_minimal sdiff_subset (closed_plane Ω i)) ?_
  intro q hq
  rw [mem_closure_iff]
  intro W ho hw
  obtain ⟨z,hz,he,hs⟩ := move_one (Ω := Ω) q ho hw j
  exact ⟨z,hz,(hs i hne).trans hq,he⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial
