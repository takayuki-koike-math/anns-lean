module

public import ANNS.ChapterIII.IntegralFiniteUnion
public import ANNS.ChapterI.FiniteCoverInduction
public import ANNS.ChapterI.TriangulatedGoodCover

/-! # ANNS III.2.56. A compact triangulated space has finitely generated integral homology -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set
namespace ANNS.ChapterIII.FiniteHomology

open ANNS.AlgebraicTopology MayerVietoris SmallSingular
open scoped Classical Simplicial

variable {X : Type} [TopologicalSpace X]

open TopologicalSpace SimplicialStars

def below {A B : Set X} (h : A ⊆ B) : ((Subtype.val : B → X) ⁻¹' A) ≃ₜ A where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,h x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.subtype_mk _).subtype_mk _

theorem union (U V : Opens X) (hu : FiniteGroups U) (hv : FiniteGroups V)
    (hi : FiniteGroups ↥(U ⊓ V : Opens X)) : FiniteGroups ↥(U ⊔ V : Opens X) := by
  let j := (Subtype.val : ↥(U ⊔ V : Opens X) → X)
  apply two_sets (j ⁻¹' U) (j ⁻¹' V) (U.isOpen.preimage continuous_subtypeVal)
    (V.isOpen.preimage continuous_subtypeVal)
  · rw [← preimage_union]
    exact eq_univ_of_forall fun x ↦ x.property
  · exact transport (below subset_union_left) hu
  · exact transport (below subset_union_right) hv
  · rw [← preimage_inter]
    exact transport (below (inter_subset_left.trans subset_union_left)) hi

theorem finite_cover {ι : Type} (s : Finset ι) (U : ι → Opens X)
    (hg : ∀ t : Finset ι, t.Nonempty → t ⊆ s →
      ((t.inf U : Opens X) : Set X).Nonempty → ContractibleSpace (t.inf U : Opens X)) :
    FiniteGroups ↥(s.sup U : Opens X) := by
  apply FiniteCoverInduction.finite_union (fun V : Opens X ↦ FiniteGroups V) _ union
  · intro t ht hts
    by_cases he : ((t.inf U : Opens X) : Set X).Nonempty
    · have := hg t ht hts he
      exact good
    · have : IsEmpty ↥(t.inf U : Opens X) := ⟨fun x ↦ he ⟨x.val,x.property⟩⟩
      exact empty _
  · exact empty (∅ : Set X)

theorem triangulated [CompactSpace X] {ι : Type} (T : Triangulation X ι) :
    FiniteGroups X := by
  let := T.finite_vertices
  let := Fintype.ofFinite T.Vertex
  let U (v : T.Vertex) : Opens X := ⟨T.openStar v,T.isOpen_openStar v⟩
  have hg : FiniteGroups ↥(Finset.univ.sup U : Opens X) := by
    apply finite_cover
    intro t ht _
    change ((t.inf U : Opens X) : Set X).Nonempty →
      ContractibleSpace ↥((t.inf U : Opens X) : Set X)
    rw [Opens.coe_finset_inf,Finset.inf_eq_iInf]
    exact T.intersection_contractible t ht
  have he : Finset.univ.sup U = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨v,hv⟩ : ∃ v,x ∈ T.openStar v := mem_iUnion.mp (T.iUnion_openStar.symm ▸ mem_univ x)
    exact (show U v ≤ Finset.univ.sup U from Finset.le_sup (Finset.mem_univ v)) hv
  rw [he] at hg
  exact transport (Homeomorph.Set.univ X).symm hg

end ANNS.ChapterIII.FiniteHomology
