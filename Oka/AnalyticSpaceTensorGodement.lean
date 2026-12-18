module

public import Oka.AnalyticSpaceTensorDescent
public import Oka.GodementSequence

/-! Tensoring a discontinuous family by a local section, as a morphism of analytic modules. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule


namespace Tensor
variable {W X Y Z : AnalyticSpace} {U V : Opens X}
variable {M N P L M' N' : SheafOfModules.{0} X.R}

def familyPair (M N : SheafOfModules.{0} X.R) :
    Pairing M (Godement.sheaf X.scalars N) (Godement.sheaf X.scalars (obj M N)) where
  app {U} s t := (show Godement.family X.scalars (obj M N) U from fun p =>
    stalkEquiv M N p.val (pureAt (ComplexStalk.germ X.scalars M p.property s)
      (Godement.sections X.scalars N U t p)))
  add_left := by
    intro U s s' t
    funext p
    let z := Godement.sections X.scalars N U t p
    refine (congrArg (fun y => stalkEquiv M N p.val (pureAt y z))
      (at_add X.scalars p.property s s')).trans ?_
    rw [pure_add,map_add]
    rfl
  add_right := by
    intro U s t t'
    funext p
    let y := ComplexStalk.germ X.scalars M p.property s
    let z := Godement.sections X.scalars N U t p
    let z' := Godement.sections X.scalars N U t' p
    change stalkEquiv M N p.val (pureAt y (z+z')) = _
    rw [add_pure,map_add]
    rfl
  smul_left := by
    intro U a s t
    funext p
    let z := Godement.sections X.scalars N U t p
    refine (congrArg (fun y => stalkEquiv M N p.val (pureAt y z))
      (act_germ X.scalars M p.property a s).symm).trans ?_
    rw [pure_smul,map_smul]
    rfl
  smul_right := by
    intro U a s t
    funext p
    let y := ComplexStalk.germ X.scalars M p.property s
    let z := Godement.sections X.scalars N U t p
    change stalkEquiv M N p.val (pureAt y (act (StalkRing.germ X.R p.property a) z)) = _
    rw [smul_pure,map_smul]
    rfl
  res := by
    intro U V i s t
    funext p
    exact congrArg (fun y => stalkEquiv M N p.val
      (pureAt y (Godement.sections X.scalars N U t ⟨p.val,i p.property⟩)))
      (at_res X.scalars i p.property s).symm

def family (M N : SheafOfModules.{0} X.R) :
    obj M (Godement.sheaf X.scalars N) ⟶ Godement.sheaf X.scalars (obj M N) :=
  (familyPair M N).desc

theorem family_pair (s : Sec M U) (t : Sec (Godement.sheaf X.scalars N) U) (p : U) :
    Godement.sections X.scalars (obj M N) U (action (family M N) U (pair s t)) p =
      stalkEquiv M N p.val (pureAt (ComplexStalk.germ X.scalars M p.property s)
        (Godement.sections X.scalars N U t p)) :=
  congrArg (fun v => Godement.sections X.scalars (obj M N) U v p) ((familyPair M N).desc_pair s t)

@[reassoc]
theorem family_natural (a : M ⟶ M') (b : N ⟶ N') :
    map a (Godement.map X.scalars b) ≫ family M' N' =
      family M N ≫ Godement.map X.scalars (map a b) := by
  apply Tensor.ext
  intro U s t
  apply (Godement.sections X.scalars _ U).injective
  funext p
  rw [← action_comp,← action_comp,map_pair,family_pair,Godement.map_apply,
    Godement.map_apply,family_pair,natural,mapAt_pure,morph_germ]

@[reassoc]
theorem family_insert (M N : SheafOfModules.{0} X.R) :
    map (𝟙 M) (Godement.insert X.scalars N) ≫ family M N =
      Godement.insert X.scalars (obj M N) := by
  apply Tensor.ext
  intro U s t
  apply (Godement.sections X.scalars _ U).injective
  funext p
  rw [← action_comp,map_pair,family_pair,Godement.insert_apply,stalkEquiv_pair]
  rfl
end Tensor
end Oka.Grauert.AnalyticSpace
