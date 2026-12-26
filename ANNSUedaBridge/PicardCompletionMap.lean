module

public import ANNSUedaBridge.PicardGermLine

/-! # ANNS IV.6.9. The homomorphism induced by the completion of convergent germs -/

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

open FramePullback Descent
open FormalSpace (ambient object)
variable (A : ANM)

/-- The ringed-space map on the fixed support, given by completing the germs. -/
abbrev completionMap :
    (object A.I).space.toRingedSpace ⟶ Near.subspace A.X A.support :=
  PullbackStalk.baseSharp (ambient A.I)

theorem units_factor :
    onUnits (Near.inclusion A.X A.support) ≫
      (BaseMap.push (Trace.incl (X := A.X.space.toTopCat) A.support)).map
        (onUnits (completionMap A)) = onUnits (ambient A.I) := by
  ext U z
  apply (unitSection (object A.I).space.toRingedSpace _).injective
  apply Additive.toMul.injective
  apply Units.ext
  exact ConcreteCategory.congr_hom
    (congrArg (fun a => a.hom.app U) (remark_3_93 (ambient A.I)))
    ((unitSection A.X.space.toRingedSpace U.unop) z).toMul.val

theorem completedUnits_factor :
    (germUnits A.X A.support).hom ≫ onUnits (completionMap A) = completedUnits A := by
  let j := Trace.incl (X := A.X.space.toTopCat) A.support
  exact ((BaseMap.adj j).homEquiv_naturality_right_symm
    (onUnits (Near.inclusion A.X A.support)) (onUnits (completionMap A))).symm.trans
    (congrArg (BaseMap.adjoint j) (units_factor A))

private theorem pull_identity {X : TopCat.{0}} {F G : AbSheaf X}
    (a : F ⟶ G) (x : Hs F 1) :
    BaseMap.pullSheaf (𝟙 X) (G := G) a 1 x = Sheaf.H.map a 1 x := by
  have h := BaseMap.pullSheaf_square (𝟙 X) (BaseMap.identity F)
    (G' := G) a (𝟙 F) a (by ext U s; rfl) x
  rw [Comparison.map_id,BaseMap.pullSheaf_id] at h
  exact h

/-- In the second presentation of (304), (305) is pullback by completion of rings. -/
theorem rho_pic (k : IsCompact A.support) (p : neighborhoodPic A) :
    rho A p = picMap (completionMap A) (equation_304_pic A k p) := by
  apply (derived (object A.I).space.toRingedSpace).injective
  rw [equation_305 A k,derived_natural]
  let j := Near.subspace A.X A.support
  have e : derived j (equation_304_pic A k p) =
      Sheaf.H.map (germUnits A.X A.support).hom 1 (equation_304 A k p) :=
    (derived j).apply_symm_apply _
  rw [e]
  refine Eq.trans ?_ (pull_identity (G := units (object A.I).space.toRingedSpace)
    (F := units j) (onUnits (completionMap A)) _).symm
  rw [BaseMap.map_compose,completedUnits_factor]

end ANNS.ChapterIV.JetTopology.ComparisonLine.AlongCenter
