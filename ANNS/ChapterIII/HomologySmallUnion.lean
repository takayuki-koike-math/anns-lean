module

public import ANNS.ChapterIII.HomologyUnionImage

/-! # Small chains in a union viewed in one fixed ambient space -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology
namespace ANNS.ChapterIII.FiniteHomology

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Simplicial

variable {X : Type} [TopologicalSpace X] {U V W : Set X}

abbrev H (q : ℕ) : SSet.{0} ⥤ ModuleCat.{0} ℤ :=
  ((SSet.chainComplexFunctor _).obj coeff.{0}) ⋙
    homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q

theorem up (U V : Set X) : inSubset X U ⊔ inSubset X V ≤ inSubset X (U ∪ V) :=
  sup_le (inSubset_mono _ subset_union_left) (inSubset_mono _ subset_union_right)

/-- For subsets U,V of a common space, the small chains of the cover
of U∪V by U,V map into the union of the two ambient subcomplexes. -/
theorem lift_small (U V : Set X) :
    let j := (Subtype.val : ↥(U ∪ V) → X)
    let S := inSubset ↥(U ∪ V) (j ⁻¹' U) ⊔ inSubset ↥(U ∪ V) (j ⁻¹' V)
    ∃ f : (S : SSet) ⟶ ((inSubset X U ⊔ inSubset X V : (singular X).Subcomplex) : SSet),
      f ≫ SSet.Subcomplex.homOfLE (up U V) = S.ι ≫ (subsetIso X (U ∪ V)).hom := by
  intro j S
  let a := S.ι ≫ TopCat.toSSet.map (subsetInclusion X (U ∪ V))
  have ha : SSet.Subcomplex.range a ≤ inSubset X U ⊔ inSubset X V := by
    rintro k _ ⟨s,rfl⟩
    change a.app k s ∈ (inSubset X U).obj k ∨ a.app k s ∈ (inSubset X V).obj k
    rcases (show s.val ∈ (inSubset ↥(U ∪ V) (j ⁻¹' U)).obj k ∨
      s.val ∈ (inSubset ↥(U ∪ V) (j ⁻¹' V)).obj k from s.property) with h|h
    · exact Or.inl ((mem_inSubset_iff _ _ _ _).mpr ((mem_inSubset_iff ↥(U ∪ V) (j ⁻¹' U) k s.val).mp h))
    exact Or.inr ((mem_inSubset_iff _ _ _ _).mpr ((mem_inSubset_iff ↥(U ∪ V) (j ⁻¹' V) k s.val).mp h))
  refine ⟨SSet.Subcomplex.lift a ha,?_⟩
  apply (cancel_mono (inSubset X (U ∪ V)).ι).mp
  rw [Category.assoc,Category.assoc,SSet.Subcomplex.homOfLE_ι,
    SSet.Subcomplex.lift_ι,subsetIso_augmentation]

theorem up_epi (hu : IsOpen U) (hv : IsOpen V) (q : ℕ) :
    Epi (induced (up U V) q) := by
  let j := (Subtype.val : ↥(U ∪ V) → X)
  let S := inSubset ↥(U ∪ V) (j ⁻¹' U) ⊔ inSubset ↥(U ∪ V) (j ⁻¹' V)
  have hc : j ⁻¹' U ∪ j ⁻¹' V = univ := by
    rw [← preimage_union]
    exact eq_univ_of_forall fun x => x.property
  let w := unionIso ↥(U ∪ V) _ _ (hu.preimage continuous_subtypeVal)
    (hv.preimage continuous_subtypeVal) hc q
  obtain ⟨f,hf⟩ := lift_small U V
  apply epi_of_epi_fac (f := (H q).map f)
    (h := w.hom ≫ (H q).map (subsetIso X (U ∪ V)).hom)
  change (H q).map f ≫ (H q).map (SSet.Subcomplex.homOfLE (up U V)) =
    (H q).map S.ι ≫ (H q).map (subsetIso X (U ∪ V)).hom
  rw [← Functor.map_comp,← Functor.map_comp,hf]

end ANNS.ChapterIII.FiniteHomology
