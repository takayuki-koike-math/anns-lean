module

public import ANNS.ChapterIII.HomologyImageUnion
public import ANNS.ChapterIII.ComplexLocalContraction

/-! # Actual homology of inclusions and nullhomotopic inclusions -/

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

variable {X : Type} [TopologicalSpace X] {U V : Set X}

abbrev integral (q : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℤ :=
  (_root_.AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) q).obj coeff.{0}

theorem inclusion_square (h : U ⊆ V) (n : ℕ) :
    (localIso X U n).inv ≫ induced (inSubset_mono X h) n =
      (integral n).map (TopCat.ofHom (ContinuousMap.inclusion h)) ≫ (localIso X V n).inv := by
  let f := TopCat.ofHom (ContinuousMap.inclusion h)
  have he : (subsetIso X U).hom ≫ SSet.Subcomplex.homOfLE (inSubset_mono X h) =
      TopCat.toSSet.map f ≫ (subsetIso X V).hom := by
    apply (cancel_mono (inSubset X V).ι).mp
    rw [Category.assoc,Category.assoc,SSet.Subcomplex.homOfLE_ι,
      subsetIso_augmentation,subsetIso_augmentation,← Functor.map_comp]
    rfl
  change (H n).map (subsetIso X U).hom ≫
    (H n).map (SSet.Subcomplex.homOfLE (inSubset_mono X h)) =
    (H n).map (TopCat.toSSet.map f) ≫ (H n).map (subsetIso X V).hom
  rw [← Functor.map_comp,he,Functor.map_comp]

theorem image_iff (h : U ⊆ V) (n : ℕ) :
    Image U V n ↔ FiniteImage ((integral n).map (TopCat.ofHom (ContinuousMap.inclusion h))) := by
  constructor
  · rintro ⟨_,hg⟩
    have hj := (FiniteImage.pre (localIso X U n).inv hg).post (localIso X V n).hom
    rw [inclusion_square h n,Category.assoc,Iso.inv_hom_id,Category.comp_id] at hj
    exact hj
  intro hg
  refine ⟨h,?_⟩
  apply FiniteImage.of_epi (f:=(localIso X U n).inv)
  rw [inclusion_square]
  exact hg.post _

theorem null_image (h : U ⊆ V) (hn : (ContinuousMap.inclusion h).Nullhomotopic) (n : ℕ) :
    Image U V n := by
  obtain ⟨p,⟨hp⟩⟩ := hn
  rw [image_iff h]
  have he : (integral n).map (TopCat.ofHom (ContinuousMap.inclusion h)) =
      (integral n).map (TopCat.ofHom (ContinuousMap.const U p)) :=
    singularHomologyMap_homotopic hp coeff.{0} n
  let a := TopCat.ofHom (ContinuousMap.const U (PUnit.unit : PUnit.{1}))
  let b := TopCat.ofHom (ContinuousMap.const PUnit.{1} p)
  rw [he,show TopCat.ofHom (ContinuousMap.const U p) = a ≫ b from rfl,Functor.map_comp]
  have : Module.Finite ℤ ((integral n).obj (TopCat.of PUnit.{1})) := good n
  exact FiniteImage.pre _ (FiniteImage.of_source _)

end ANNS.ChapterIII.FiniteHomology
