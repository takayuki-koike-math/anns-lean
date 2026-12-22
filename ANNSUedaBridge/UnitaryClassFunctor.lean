module

public import ANNSUedaBridge.FlatClassPull

/-! # ANNS IV.6.4–5. Naturality of the map from unitary characters to the analytic Picard group. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open ANNS.AlgebraicTopology ANNS.LineClass ANNS.CousinData ANNS.CousinData.Flat
open Potentials FlatLines OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ANNS.ChapterII.Transition FlatClass FlatClass.Extension
open scoped Classical
namespace ComparisonLine
attribute [local instance] has_ext
variable {R T : LocRingSpC} {X : TopCat.{0}} {Z : Set X}
set_option maxHeartbeats 440000
set_option maxRecDepth 5500
variable {Y : TopCat.{0}}

abbrev under (f : T ⟶ R) : T.space.toRingedSpace ⟶ R.space.toRingedSpace :=
  InducedCategory.homMk f.val.toHom

variable (f : T ⟶ R)

theorem scalar_compatible (U : Opens R.space) (s : FlatLines.Phase R U) :
    f.val.c.app (op U) (FlatLines.scalar R s) =
      FlatLines.scalar T ((BaseMap.constant f.val.base (Additive Circle)).hom.app (op U) s) := by
  symm
  apply FlatLines.scalar_ext (FlatLines.scalar_germ _)
  intro p
  let q : U := ⟨f.val.base p.val,p.property⟩
  refine (PresheafedSpace.stalkMap_germ_apply f.val.toHom U p.val q.property
    (FlatLines.scalar R s)).symm.trans ?_
  rw [FlatLines.scalar_germ s q]
  refine (PresheafedSpace.stalkMap_germ_apply f.val.toHom ⊤ p.val trivial
    (R.scalar (FlatLines.phase R s q))).trans ?_
  exact congrArg (QuotientCoherence.germAt T (x:=p.val) (U:=⊤) trivial)
    (f.property (FlatLines.phase R s q))

theorem constant_square :
    FlatLines.inclusion R ≫ FramePullback.onUnits (under f) =
      BaseMap.constant f.val.base (Additive Circle) ≫
        (BaseMap.push f.val.base).map (FlatLines.inclusion T) := by
  ext U s
  apply (Descent.unitSection T.space.toRingedSpace _).injective
  exact Additive.toMul.injective (Units.ext (scalar_compatible f U.unop s))

theorem natural (a : Phase R.space.toTopCat) :
    FramePullback.picMap (under f) (FlatLines.I R a) =
      FlatLines.I T (action (X:=R.space.toTopCat) (Y:=T.space.toTopCat) Circle f.val.base.hom a) := by
  apply (Descent.remark_3_104 _).injective
  rw [FramePullback.natural,FlatLines.I_cech,FlatLines.I_cech,pull_constant f.val.base]
  exact BaseMap.pullGlobal_square f.val.base _ _ _ _ (constant_square f) a

end ComparisonLine
end
end ANNS.ChapterIV.JetTopology
