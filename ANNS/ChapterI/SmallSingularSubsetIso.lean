module

public import ANNS.ChapterI.SmallSingularSubcomplex
public import ANNS.ChapterI.CechSimplicialComplex
public import ANNS.ChapterI.SimplicialOrdinaryCohomology

/-! # Subsets and their actual singular subcomplexes

The range model is isomorphic to the singular set of the actual subspace.
It preserves arbitrary intersections, so Cech columns use the actual
ordinary singular theory of finite intersections.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial

namespace ANNS.SmallSingular

universe u
variable (X : Type u) [TopologicalSpace X]

instance subsetInclusion_mono (U : Set X) : Mono (subsetInclusion X U) :=
  (TopCat.mono_iff_injective _).mpr Subtype.val_injective

instance singularSubsetInclusion_mono (U : Set X) :
    Mono (TopCat.toSSet.map (subsetInclusion X U)) := by
  apply NatTrans.mono_of_mono_app

def subsetIso (U : Set X) : singular U ≅ (inSubset X U : SSet) :=
  asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (subsetInclusion X U)))

theorem subsetIso_augmentation (U : Set X) :
    (subsetIso X U).hom ≫ (inSubset X U).ι=TopCat.toSSet.map (subsetInclusion X U) := rfl

theorem inSubset_iInter {κ : Type*} (U : κ → Set X) :
    inSubset X (⋂ i,U i)=⨅ i,inSubset X (U i) := by
  ext a s
  simp only [mem_inSubset_iff]
  simp only [Set.mem_iInter,Subfunctor.iInf_obj,mem_inSubset_iff]
  exact forall_comm

def intersectionIso {κ : Type*} (U : κ → Set X) {q : ℕ} (t : Fin (q+1) → κ) :
    singular (⋂ i,U (t i)) ≅ (CechSimplicial.intersection (inSubset X ∘ U) t : SSet) :=
  (subsetIso X (⋂ i,U (t i))) ≪≫ SSet.Subcomplex.eqToIso (inSubset_iInter X (fun i ↦ U (t i)))

end ANNS.SmallSingular
