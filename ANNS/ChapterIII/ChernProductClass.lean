module

public import ANNS.ChapterIII.ChernProductForms
public import ANNS.ChapterIII.DeRhamNaturality
public import ANNS.ChapterIII.PicardFrameClass
public import ANNS.ChapterIII.LineBundleOperations

/-! # ANNS III.2.146, (202)–(204). The common curvature cocycle represents the additive Picard class -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.ChernProduct

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}


open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory AnalyticGeometry
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Comparison.BaseMap RealComparison
open AlgebraicGeometry
attribute [local instance] OrderedCech.has_ext

def cycle (v : Factor A) : (line A).ClosedReal ⊤ 2 :=
  pullCycle (F := 𝟙 (TopCat.of X)) v.obj.data (line A) (Atlas.identity A) ⊤ 2
    (v.metric.chernCocycle ⊤)

def cl (v : Factor A) := (line A).drClass ⊤ 2 (cycle v)

theorem cycle_base (v : Factor A) : (line A).asBase (cycle v).val = curvature v.metric := rfl

variable [T2Space X] [ParacompactSpace X]

theorem cl_picard (h : IsComplexSpace A.object) (v : Factor A) :
    deRhamTwo (X := TopCat.of X) (line A) (cl v) =
      pullConstant (𝟙 (TopCat.of X)) ℝ 2
        (Sheaf.H.map (integersReal (TopCat.of X)) 2 (Picard.c1 h (Line.cl v.obj))) := by
  have hn := (deRhamTwo_natural (F := 𝟙 (TopCat.of X)) v.obj.data (line A) (Atlas.identity A)
    (v.metric.realClass ⊤))
  rw [Metric.proposition_2_22 (X:=TopCat.of X),realC1] at hn
  rw [Picard.Manifold.c1_eq v.obj h]
  exact hn

include A in
theorem cl_congr (h : IsComplexSpace A.object) (u v : Factor A)
    (e : Picard.c1 h (Line.cl u.obj) = Picard.c1 h (Line.cl v.obj)) : cl u = cl v := by
  apply (deRhamTwo (X := TopCat.of X) (line A)).injective
  rw [cl_picard h,cl_picard h,e]

include A in
theorem cl_add (h : IsComplexSpace A.object) (u v w : Factor A)
    (e : Line.cl w.obj = Line.cl u.obj + Line.cl v.obj) : cl w = cl u + cl v := by
  apply (deRhamTwo (X := TopCat.of X) (line A)).injective
  rw [map_add,cl_picard h,cl_picard h,cl_picard h,e,map_add,map_add,map_add]

theorem cl_tensor (h : IsComplexSpace A.object) (u v : Factor A)
    (m : (Line.tensor u.obj v.obj).data.Metric) :
    cl (A := A) ⟨Line.tensor u.obj v.obj,m⟩ = cl u + cl v :=
  cl_add h u v _ (Line.tensor_class u.obj v.obj)

end ANNS.ChapterIII.ComplexGeometry.ChernProduct