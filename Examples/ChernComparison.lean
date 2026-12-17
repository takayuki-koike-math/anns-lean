import ANNS.ChapterIII.ChernComparison

noncomputable section

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry
open scoped Manifold ContDiff Topology Classical

variable {X Y : TopCat.{0}}
    {A : Atlas X} {B : Atlas Y} {n m : ℕ}

open TopologicalSpace CategoryTheory CategoryTheory.Limits
open HolBundle Bidegree Bidegree.WithFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


open ANNS.ChapterII.OrderedCech.Comparison.BaseMap

variable [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    (L : Object A 1) (h : L.data.Metric)

example : L.data.deRhamTwo (h.realClass ⊤) = L.data.realC1 :=
  h.proposition_2_22

example : L.data.deRhamTwo.symm L.data.realC1 = L.data.drClass ⊤ 2 (h.chernCocycle ⊤) :=
  h.realC1_representative

variable {f : Y ⟶ X} (hf : B.Regular A f)

example : (L.data.pullObject hf).data.c1 = pullConstant f ℤ 2 L.data.c1 :=
  L.data.c1_pull hf

example (g : (L.data.pullObject hf).data.Metric) :
    L.data.pullDR (L.data.pullObject hf).data hf ⊤ 2 (h.realClass ⊤) = g.realClass ⊤ :=
  h.proposition_2_22_natural hf g
