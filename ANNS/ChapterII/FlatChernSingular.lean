module

public import ANNS.ChapterII.FlatChernKernel
public import ANNS.ChapterII.SingularEdgeSheaf
public import ANNS.ChapterII.ContinuousAtlasTriangulated

/-! # ANNS II.3.86–88. Singular Chern classes on every paracompact Hausdorff base. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.ContinuousAtlas

open ANNS.AlgebraicTopology CousinData
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Transition ExponentialSequence
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} [T2Space X] [ParacompactSpace X]
    {ι : Type}


def singularClass (X : TopCat.{0}) [T2Space X] [ParacompactSpace X] :
    LineClass.Lines X →+ LineClass.IntegralH2 X :=
  (SingularEdge.sheafMap X ℤ 2).comp (chernAddEquiv X).toAddMonoidHom

def singularChern (c : Cocycle ι X ℂˣ) : LineClass.IntegralH2 X :=
  SingularEdge.sheafMap X ℤ 2 (chern c)

theorem singularClass_apply (P : Presentation X ℂˣ ℂ) :
    singularClass X (bundleClass P) = singularChern P.atlas.cocycle := rfl

theorem singularChern_tensor (P Q : Presentation X ℂˣ ℂ) :
    singularChern (tensorBundle P Q).atlas.cocycle =
      singularChern P.atlas.cocycle + singularChern Q.atlas.cocycle := by
  simp only [singularChern,chern_tensor,map_add]

theorem singularChern_dual (P : Presentation X ℂˣ ℂ) :
    singularChern (dualBundle P).atlas.cocycle = -singularChern P.atlas.cocycle := by
  simp only [singularChern,chern_dual,map_neg]

theorem singularClass_triangulation (T : SimplicialStars.Triangulation X ι)
    (L : LineClass.Lines X) :
    singularClass X L = LineClass.remark_I_7_37 T L := by
  change SingularEdge.sheafMap X ℤ 2 (example_3_86_lines X L) = _
  rw [← chern_commutes T,SingularEdge.sheafMap_good]

theorem singularChern_flat (c : Cocycle ι X ℂˣ) (hc : c.IsFlat) :
    Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X)
      (fromInteger ℂ 1) 2 (singularChern c) = 0 := by
  rw [singularChern,← SingularEdge.sheafMap_natural,flat_killed c hc,map_zero]

def example_3_86_lc (hX : LocallyContractibleSpace X) :
    LineClass.Lines X ≃+ LineClass.IntegralH2 X :=
  (chernAddEquiv X).trans (SingularEdge.sheaf hX ℤ 2)

theorem example_3_86_lc_apply (hX : LocallyContractibleSpace X) (P : Presentation X ℂˣ ℂ) :
    example_3_86_lc hX (bundleClass P) = singularChern P.atlas.cocycle := rfl

theorem singularClass_bijective (hX : LocallyContractibleSpace X) :
    Function.Bijective (singularClass X) := (example_3_86_lc hX).bijective

theorem singularChern_range (hX : LocallyContractibleSpace X) (x : LineClass.IntegralH2 X) :
    (∃ (J : Type) (d : Cocycle J X ℂˣ), d.IsFlat ∧ singularChern d = x) ↔
      Integral.SimplicialCochains.ordinaryCoefficientMap (SmallSingular.singular X)
        (fromInteger ℂ 1) 2 x = 0 := by
  obtain ⟨z,rfl⟩ := (SingularEdge.sheafMap_bijective hX ℤ 2).2 x
  rw [← SingularEdge.sheafMap_natural,← map_zero (SingularEdge.sheafMap X ℂ 2),
    (SingularEdge.sheafMap_bijective hX ℂ 2).1.eq_iff,← flat_range]
  simp only [singularChern,(SingularEdge.sheafMap_bijective hX ℤ 2).1.eq_iff]

end ANNS.ChapterII.ContinuousAtlas
