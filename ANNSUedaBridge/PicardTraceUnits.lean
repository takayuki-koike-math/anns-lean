module

public import ANNSUedaBridge.NeighborhoodPicardEquality
public import ANNSUedaBridge.FormalIVInverse
public import ANNSUedaBridge.NeighborhoodModelDefinition
public import ANNS.ChapterII.CompactOpenComparison
public import ANNS.ChapterII.FramePullbackFunctor
public import ANNS.ChapterII.CechBaseStalk
public import ANNS.ChapterII.CechBaseLaws
public import ANNS.ChapterIII.InverseImageCriterion

/-! # ANNS IV.6.9. Pullback of the sheaf of units along a restriction of rings -/

@[expose] public section
noncomputable section
namespace ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open OrderedCech OrderedCech.Comparison
open ANNS.ChapterIV.SteinLimit
open FormalPrinciple.Change
open Function Set
open scoped Classical
attribute [local instance] has_ext
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 270000
set_option maxRecDepth 5300
set_option Elab.async false

open Descent FramePullback
variable {X Y : RingedSpace.{0}} {U V : Opens X} {x : X}

/-- A unit in a ring stalk has a representative that is a section of the unit sheaf. -/
theorem unitRepresentative (a : X.presheaf.stalk x) (h : IsUnit a) :
    ∃ (U : Opens X) (hx : x ∈ U) (s : S (units X).obj U),
      X.presheaf.germ U x hx ((unitSection X U) s).toMul.val = a := by
  obtain ⟨V,hx,s,rfl⟩ := X.presheaf.exists_germ_eq a
  let W := X.basicOpen (U := V) s
  have hx' : x ∈ W := (X.mem_basicOpen s x hx).mpr h
  let i : W ⟶ V := homOfLE (X.basicOpen_le s)
  have t : IsUnit (X.presheaf.map i.op s) := by
    apply X.isUnit_of_isUnit_germ
    intro y hy
    rw [X.presheaf.germ_res_apply]
    exact (X.mem_basicOpen s y (i.le hy)).mp hy
  refine ⟨W,hx',(unitSection X W).symm (Additive.ofMul t.unit),?_⟩
  exact X.presheaf.germ_res_apply i x hx' s

theorem unitGerm_eq (hx : x ∈ U) (hy : x ∈ V)
    (s : S (units X).obj U) (t : S (units X).obj V) :
    TopCat.Presheaf.germ (units X).obj U x hx s = TopCat.Presheaf.germ (units X).obj V x hy t ↔
      X.presheaf.germ U x hx ((unitSection X U) s).toMul.val =
        X.presheaf.germ V x hy ((unitSection X V) t).toMul.val := by
  constructor
  · intro e
    obtain ⟨W,hw,i,j,h⟩ := TopCat.Presheaf.germ_eq (units X).obj x hx hy s t e
    rw [← X.presheaf.germ_res_apply i x hw,← X.presheaf.germ_res_apply j x hw]
    exact congrArg (fun b => X.presheaf.germ W x hw ((unitSection X W) b).toMul.val) h
  · intro e
    obtain ⟨W,hw,i,j,h⟩ := X.presheaf.germ_eq x hx hy _ _ e
    rw [← TopCat.Presheaf.germ_res_apply (units X).obj i x hw,← TopCat.Presheaf.germ_res_apply (units X).obj j x hw]
    exact congrArg (TopCat.Presheaf.germ (units X).obj W x hw)
      ((unitSection X W).injective (Additive.toMul.injective (Units.ext h)))

variable (f : Y ⟶ X)
abbrev unitComparison := BaseMap.adjoint f.hom.base (onUnits f)

abbrev unitAtPoint (y : Y) :=
  (BaseMap.stalkUnit f.hom.base (units X) y).hom ≫
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map (unitComparison f).hom

theorem unitAtPoint_germ (y : Y) (hy : f.hom.base y ∈ U) (s : S (units X).obj U) :
    unitAtPoint f y (TopCat.Presheaf.germ (units X).obj U (f.hom.base y) hy s) =
      TopCat.Presheaf.germ (units Y).obj (BaseMap.pre f.hom.base U) y hy ((onUnits f).hom.app (op U) s) := by
  rw [unitAtPoint,ConcreteCategory.comp_apply,BaseMap.stalkUnit_germ]
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply (BaseMap.pre f.hom.base U) y hy
    (unitComparison f).hom (BaseMap.sec f.hom.base (BaseMap.unit f.hom.base (units X)) U s)).trans ?_
  exact congrArg (TopCat.Presheaf.germ (units Y).obj (BaseMap.pre f.hom.base U) y hy)
    (BaseMap.sec_unit f.hom.base (onUnits f) U s).symm

theorem unitsIsoOfStalk (hf : ∀ y, IsIso (f.hom.stalkMap y)) :
    IsIso (unitComparison f) := by
  apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso _).mpr
  intro y
  suffices IsIso (unitAtPoint f y) from
    IsIso.of_isIso_comp_left (BaseMap.stalkUnit f.hom.base (units X) y).hom _
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hs := (ConcreteCategory.isIso_iff_bijective _).mp (hf y)
  constructor
  · intro a b e
    obtain ⟨U,hu,s,rfl⟩ := TopCat.Presheaf.exists_germ_eq (units X).obj a
    obtain ⟨V,hv,t,rfl⟩ := TopCat.Presheaf.exists_germ_eq (units X).obj b
    rw [unitAtPoint_germ,unitAtPoint_germ,unitGerm_eq] at e
    rw [unitGerm_eq]
    apply hs.1
    rw [PresheafedSpace.stalkMap_germ_apply,PresheafedSpace.stalkMap_germ_apply]
    exact e
  · intro b
    obtain ⟨V,hv,t,rfl⟩ := TopCat.Presheaf.exists_germ_eq (units Y).obj b
    let u := ((unitSection Y V) t).toMul
    let r := RingEquiv.ofBijective (f.hom.stalkMap y).hom hs
    have hp : IsUnit (Y.presheaf.germ V y hv u.val) := u.isUnit.map (Y.presheaf.germ V y hv).hom
    obtain ⟨U,hu,s,he⟩ := unitRepresentative (X := X) (x := f.hom.base y)
      _ (hp.map r.symm)
    refine ⟨TopCat.Presheaf.germ (units X).obj U (f.hom.base y) hu s,?_⟩
    rw [unitAtPoint_germ,unitGerm_eq]
    have hh := congrArg (fun z => f.hom.stalkMap y z) he
    rw [PresheafedSpace.stalkMap_germ_apply] at hh
    exact hh.trans (r.apply_symm_apply _)

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
