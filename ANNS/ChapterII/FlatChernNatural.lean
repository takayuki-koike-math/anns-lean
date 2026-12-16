module

public import ANNS.ChapterII.FlatChernPull
public import ANNS.ChapterII.FlatChernSingular
public import ANNS.ChapterII.CechBaseSingular

/-! # ANNS II.3.86–88. Pullback of the exponential boundary and of both Chern classes along arbitrary continuous maps. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open CousinData OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{0}} {ι : Type} (f : Y ⟶ X)
    {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]


open BaseMap


theorem pull_exp (n : ℕ) (z : Hs (units X) n) :
    pullConstant f ℤ (n+1) (connectingS (sequence_exact X) n z) =
      connectingS (sequence_exact Y) n (pullSheaf f (continuousMap f (Additive ℂˣ)) n z) :=
  pullSheaf_delta f (sequence_exact X) (sequence_exact Y)
    (constant f ℤ) (continuousMap f ℂ) (continuousMap f (Additive ℂˣ)) rfl rfl z

variable [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]

theorem pull_class (L : LineClass.Lines X) :
    pullConstant f ℤ 2 (chernAddEquiv X L) = chernAddEquiv Y (pullLines f L) := by
  change pullConstant f ℤ 2
    (connectingS (sequence_exact X) 1 (globalMap (units X) 1 (lineAddEquiv X L))) =
    connectingS (sequence_exact Y) 1 (globalMap (units Y) 1 (lineAddEquiv Y (pullLines f L)))
  rw [pull_exp,pullSheaf_global]
  exact congrArg (fun x ↦ connectingS (sequence_exact Y) 1 (globalMap (units Y) 1 x))
    ((lineAddEquiv Y).apply_symm_apply _).symm

theorem pull_chern (c : Cocycle ι X ℂˣ) :
    chern (c.pullback f.hom) = pullConstant f ℤ 2 (chern c) := by
  change connectingS (sequence_exact Y) 1 (globalMap (units Y) 1 (cech (c.pullback f.hom))) =
    pullConstant f ℤ 2 (connectingS (sequence_exact X) 1 (globalMap (units X) 1 (cech c)))
  rw [pull_exp,pullSheaf_global,pull_cech]

theorem singularChern_pull (c : Cocycle ι X ℂˣ) :
    singularChern (c.pullback f.hom) = ANNS.AlgebraicTopology.singularPullback ℤ f.hom 2 (singularChern c) := by
  rw [singularChern,pull_chern,sheafMap_pull]
  rfl

theorem singularClass_pull (L : LineClass.Lines X) :
    singularClass Y (pullLines f L) = ANNS.AlgebraicTopology.singularPullback ℤ f.hom 2 (singularClass X L) := by
  change SingularEdge.sheafMap Y ℤ 2 (chernAddEquiv Y (pullLines f L)) = _
  rw [← pull_class,sheafMap_pull]
  rfl

theorem pullLines_homotopic {f g : Y ⟶ X} (hY : LocallyContractibleSpace Y)
    (h : TopCat.Homotopy f g) (L : LineClass.Lines X) :
    pullLines f L = pullLines g L := by
  apply (chernAddEquiv Y).injective
  rw [← pull_class,← pull_class,pullConstant_homotopy hY h]

theorem remark_I_7_37_pull {κ : Type}
    (T : SimplicialStars.Triangulation X ι) (R : SimplicialStars.Triangulation Y κ)
    (L : LineClass.Lines X) :
    LineClass.remark_I_7_37 R (pullLines f L) =
      ANNS.AlgebraicTopology.singularPullback ℤ f.hom 2 (LineClass.remark_I_7_37 T L) := by
  rw [← singularClass_triangulation R,← singularClass_triangulation T,singularClass_pull]

end ANNS.ChapterII.ContinuousAtlas
