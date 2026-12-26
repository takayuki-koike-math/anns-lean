module

public import ANNSUedaBridge.IdealGradeInclusion

/-! # ANNS IV.2.5. Scalars -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Filter Topology
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open ANNS.ChapterIV.JetTopology
open FormalPrinciple.Change

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false

open Intrinsic JetStage
open FormalSpace.Completed ModuleTower Cartier.Pullback
open CategoryTheory.Limits
open FormalModules ANNS.ChapterIV
namespace IdealGrade

variable {R : LocRingSpC}

abbrev ringModule (R : LocRingSpC) : Sh R :=
  SheafOfModules.unit (ComplexGeometry.structureSheaf R)

def globalEquiv (M : Sh R) : M.sections ≃ Coherence.Sec M ⊤ where
  toFun s := s.val (op ⊤)
  invFun a := ⟨fun U => M.val.map (homOfLE (le_top : U.unop ≤ ⊤)).op a, by
    intro i j f
    change M.val.map f (M.val.map (homOfLE (le_top : i.unop ≤ ⊤)).op a) = M.val.map (homOfLE (le_top : j.unop ≤ ⊤)).op a
    rw [← PresheafOfModules.map_comp_apply]
    rfl⟩
  left_inv s := by
    apply Subtype.ext
    funext U
    exact s.property (homOfLE (le_top : U.unop ≤ ⊤)).op
  right_inv a := by
    change M.val.map (𝟙 (op (⊤ : Opens R.space))) a = a
    rw [PresheafOfModules.map_id]
    rfl

def pullSections (D : DefiningIdeal R) (N : Sh D.object) :
    (restrictModule D (ringModule R) ⟶ N) ≃ (ringModule D.object ⟶ N) :=
  (Modules.homEquiv D.ambient (ringModule R) N).trans
    ((SheafOfModules.unitHomEquiv _).trans ((globalEquiv (R:=R) _).trans
      ((globalEquiv (R:=D.object) N).symm.trans (SheafOfModules.unitHomEquiv N).symm)))
theorem pullSections_comp (D : DefiningIdeal R) {M N : Sh D.object}
    (f : restrictModule D (ringModule R) ⟶ M) (g : M ⟶ N) :
    pullSections D N (f ≫ g) = pullSections D M f ≫ g := by
  simp only [pullSections, Equiv.trans_apply, Modules.homEquiv,
    Adjunction.homEquiv_naturality_right, SheafOfModules.unitHomEquiv_symm_comp]
  apply Equiv.injective
  apply (globalEquiv (R:=D.object) N).injective
  rw [Equiv.apply_symm_apply]
  generalize (Modules.proposition_3_99_ii D.ambient).homEquiv _ _ f = h
  obtain ⟨s,rfl⟩ := (SheafOfModules.unitHomEquiv _).symm.surjective h
  rw [SheafOfModules.unitHomEquiv_symm_comp,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  simp only [Equiv.apply_symm_apply]
  have aux (a : M.sections) : globalEquiv N (SheafOfModules.sectionsMap g a) =
      (g.val.app (op ⊤)) (globalEquiv M a) := rfl
  rw [aux]
  exact ((globalEquiv N).apply_symm_apply _).trans
    (congrArg (fun z => (g.val.app (op ⊤)) z) ((globalEquiv M).apply_symm_apply
     ((globalEquiv (R:=R) ((Modules.direct D.ambient).obj M)) s))).symm
def ringPull (D : DefiningIdeal R) : restrictModule D (ringModule R) ≅ ringModule D.object where
  hom := (pullSections D _).symm (𝟙 _)
  inv := pullSections D _ (𝟙 _)
  hom_inv_id := by
    apply (pullSections D _).injective
    rw [pullSections_comp,Equiv.apply_symm_apply,Category.id_comp]
  inv_hom_id := by
    rw [← pullSections_comp,Category.id_comp,Equiv.apply_symm_apply]

end IdealGrade
end ANNS.ChapterIV.SteinLimit
