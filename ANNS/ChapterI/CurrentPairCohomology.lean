module

public import ANNS.ChapterI.CurrentComplexCohomology

/-! # The homology of the actual product LF-current complex

The comparison is induced by the two actual projections and inclusions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory TopologicalSpace

namespace ANNS.EuclideanCurrents

universe u v
variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    (U V : Opens E)

def pairFst : pairComplex (F := F) U V ⟶ complex (F := F) U :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.fst ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    rfl)

def pairSnd : pairComplex (F := F) U V ⟶ complex (F := F) V :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.snd ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    rfl)

def pairInl : complex (F := F) U ⟶ pairComplex (F := F) U V :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inl ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (differential U p η,differential (F := F) V p 0)=(differential U p η,0)
    rw [map_zero])

def pairInr : complex (F := F) V ⟶ pairComplex (F := F) U V :=
  ChainComplex.ofHom (fun _ ↦ ModuleCat.ofHom (LinearMap.inr ℂ _ _)) (fun p ↦ by
    simp only [complex,pairComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro η
    change (differential (F := F) U p 0,differential V p η)=(0,differential V p η)
    rw [map_zero])

theorem pair_inl_fst : pairInl (F := F) U V ≫ pairFst U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inr_snd : pairInr (F := F) U V ≫ pairSnd U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inl_snd : pairInl (F := F) U V ≫ pairSnd U V=0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_inr_fst : pairInr (F := F) U V ≫ pairFst U V=0 := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  rfl

theorem pair_total : pairFst (F := F) U V ≫ pairInl U V+
    pairSnd U V ≫ pairInr U V=𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext p
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro η
  change (η.1,0)+(0,η.2)=η
  exact Prod.ext (add_zero η.1) (zero_add η.2)

def pairHomologyEquiv (p : ℕ) : (pairComplex (F := F) U V).homology p ≃ₗ[ℂ]
    ((complex (F := F) U).homology p × (complex (F := F) V).homology p) := by
  let a := (HomologicalComplex.homologyMap (pairFst (F := F) U V) p).hom
  let b := (HomologicalComplex.homologyMap (pairSnd (F := F) U V) p).hom
  let i := (HomologicalComplex.homologyMap (pairInl (F := F) U V) p).hom
  let j := (HomologicalComplex.homologyMap (pairInr (F := F) U V) p).hom
  have ai : a.comp i=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairInl (F := F) U V) p ≫
      HomologicalComplex.homologyMap (pairFst U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,pair_inl_fst,HomologicalComplex.homologyMap_id]
    rfl
  have bj : b.comp j=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairInr (F := F) U V) p ≫
      HomologicalComplex.homologyMap (pairSnd U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,pair_inr_snd,HomologicalComplex.homologyMap_id]
    rfl
  have aj : a.comp j=0 := by
    change (HomologicalComplex.homologyMap (pairInr (F := F) U V) p ≫
      HomologicalComplex.homologyMap (pairFst U V) p).hom=0
    rw [← HomologicalComplex.homologyMap_comp,pair_inr_fst,HomologicalComplex.homologyMap_zero]
    rfl
  have bi : b.comp i=0 := by
    change (HomologicalComplex.homologyMap (pairInl (F := F) U V) p ≫
      HomologicalComplex.homologyMap (pairSnd U V) p).hom=0
    rw [← HomologicalComplex.homologyMap_comp,pair_inl_snd,HomologicalComplex.homologyMap_zero]
    rfl
  have total : i.comp a+j.comp b=LinearMap.id := by
    change (HomologicalComplex.homologyMap (pairFst (F := F) U V) p ≫
      HomologicalComplex.homologyMap (pairInl U V) p+
      HomologicalComplex.homologyMap (pairSnd U V) p ≫
      HomologicalComplex.homologyMap (pairInr U V) p).hom=LinearMap.id
    rw [← HomologicalComplex.homologyMap_comp,← HomologicalComplex.homologyMap_comp,
      ← HomologicalComplex.homologyMap_add,pair_total,HomologicalComplex.homologyMap_id]
    rfl
  refine LinearEquiv.ofLinearMap (a.prod b) (i.coprod j) ?_ ?_
  · apply LinearMap.ext
    intro η
    change (a (i η.1+j η.2),b (i η.1+j η.2))=η
    simp only [map_add]
    change ((a.comp i) η.1+(a.comp j) η.2,(b.comp i) η.1+(b.comp j) η.2)=η
    rw [ai,aj,bi,bj]
    simp
  · exact total

def pairCohomologyEquiv (p : ℕ) : (pairComplex (F := F) U V).homology p ≃ₗ[ℂ]
    (Cohomology (F := F) U p × Cohomology (F := F) V p) :=
  (pairHomologyEquiv U V p).trans ((homologyEquiv U p).prodCongr (homologyEquiv V p))

end ANNS.EuclideanCurrents

