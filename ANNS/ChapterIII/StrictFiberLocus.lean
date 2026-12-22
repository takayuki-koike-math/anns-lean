module

public import ANNS.ChapterIII.StrictFiberIdeal

/-! # ANNS III.2.71–72. Local models on products with a closed analytic subspace -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1540000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L N : LocRingSpC}
variable (P : Data R T)

open Cartier Cartier.Pullback Modification

open ANNS.ChapterIII.Coherence
variable {J : DefiningIdeal T}

theorem Data.subset_at {n : ℕ} (Q : Data R J.object)
    (hj : LocallyFinitelyGenerated J.asModule)
    (q : Q.obj.space) (hm : ModeledAt Q.obj q n) :
    ∃ p : (extendIdeal P.right J).base,
      p.val = (P.subset Q).val.base q ∧ ModeledAt (extendIdeal P.right J).object p n := by
  obtain ⟨e,he⟩ := P.fiber_iso Q hj
  have he' : e.inv ≫ (extendIdeal P.right J).inclusionMap = P.subset Q := by
    rw [← he]
    simp
  exact ⟨e.inv.val.base q,congrArg (fun f : Q.obj ⟶ P.obj => f.val.base q) he',
    hm.ofIsoAt e.symm rfl⟩

theorem Data.fiber_at {n : ℕ} {W : Set T.space} (Q : Data R (vanishing T W).object)
    (h : IsComplexSpace R) (hr : Reduced R) (k : IsComplexSpace T)
    (hw : AnalyticSubset T W) (q : Q.obj.space) (hm : ModeledAt Q.obj q n) :
    SmoothLocus.At P.obj (P.right.val.base ⁻¹' W) ((P.subset Q).val.base q) n := by
  unfold SmoothLocus.At
  rw [← P.fiber_ideal h hr k hw]
  exact P.subset_at Q (finite_vanishing k hw) q hm

theorem Data.subset_coords (Q : Data R J.object) (q : Q.obj.space) :
    P.coordinates ((P.subset Q).val.base q) =
      (Q.left.val.base q,J.inclusionMap.val.base (Q.right.val.base q)) :=
  P.coords Q.complex _ _ q

theorem Data.subset_point (Q : Data R J.object)
    (x : P.obj.space) (p : J.base) (hp : p.val = P.right.val.base x) :
    ∃ q : Q.obj.space, Q.left.val.base q = P.left.val.base x ∧
      Q.right.val.base q = p ∧ (P.subset Q).val.base q = x := by
  obtain ⟨q,hq⟩ := Q.onto (P.left.val.base x,p)
  have hl : Q.left.val.base q = P.left.val.base x := congrArg Prod.fst hq
  have hr : Q.right.val.base q = p := congrArg Prod.snd hq
  refine ⟨q,hl,hr,P.embedding.injective ?_⟩
  change P.coordinates _ = P.coordinates _
  rw [P.subset_coords,hl,hr]
  exact Prod.ext rfl hp

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Product
