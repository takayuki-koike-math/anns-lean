module

public import ANNS.ChapterIII.BranchActualIntegral

/-! # ANNS III.2.142, (198)–(199). Scalar pullback of a curvature class is independent of the presentation -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveMass

open TopologicalSpace ComplexTangent MeasureTheory
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open LocalDolbeault Plurisubharmonic.PotentialCurrent Bidegree.Transport
open scoped TensorProduct ContDiff ComplexConjugate
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
variable {n m k p q : ℕ} {Ω U : Opens (H n)} {W : Opens (H m)}
    {F : H n → H m} {G : H m → H n}

open Bundle HolBundle HolBundle.Presentation
open scoped Bundle
open CategoryTheory
open Dolbeault.ScalarForms Dolbeault.ScalarForms.Smooth.Flatness
open CurrentDR CurrentDR.Pairing
open scoped Manifold
variable {X Y : TopCat.{0}} {A : Atlas X}
    {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H 1) V)] {P : Presentation A V 1}

open ChernProduct Hodge Plurisubharmonic.Representation
open AnalyticGeometry.Integration AnalyticGeometry.Integration.Lelong
open DivisorMetric

open ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Comparison.BaseMap RealComparison
attribute [local instance] OrderedCech.has_ext

theorem id_pull_value (v : P.RealForms ⊤ 2) :
    P.pullReal (F:=𝟙 X) P (Atlas.identity A) ⊤ 2 v = v := by
  apply real_ext
  intro a x ha hu
  rw [P.pullReal_at P (F:=𝟙 X) (Atlas.identity A) v a a ha ha hu]
  change Bidegree.back (Jacobian.hol (a.coords a) (a.e x)) (realAt v a x) = _
  rw [a.coords_self ha,back_one]

variable [T2Space X] [ParacompactSpace X]
theorem transfer_class (v : P.ClosedReal ⊤ 2) :
    deRhamTwo (X:=X) (line A) ((line A).drClass ⊤ 2
      (P.pullCycle (F:=𝟙 X) (line A) (Atlas.identity A) ⊤ 2 v)) =
      deRhamTwo (X:=X) P (P.drClass ⊤ 2 v) := by
  have hi : P.pullDR (F:=𝟙 X) P (Atlas.identity A) ⊤ 2 (P.drClass ⊤ 2 v) = P.drClass ⊤ 2 v :=
    congrArg (P.drClass ⊤ 2) (show P.pullCycle (F:=𝟙 X) P (Atlas.identity A) ⊤ 2 v = v from
      Subtype.ext (id_pull_value v.val))
  exact (P.deRhamTwo_natural (F:=𝟙 X) (line A) (Atlas.identity A) (P.drClass ⊤ 2 v)).trans
    ((P.deRhamTwo_natural (F:=𝟙 X) P (Atlas.identity A) (P.drClass ⊤ 2 v)).symm.trans
      (congrArg (deRhamTwo (X:=X) P) hi))

variable {B : Atlas Y} [T2Space Y] [ParacompactSpace Y]
    {W : Y → Type} [∀ y, AddCommGroup (W y)] [∀ y, Module ℂ (W y)]
    [TopologicalSpace (TotalSpace (H 1) W)] (Q : Presentation B W 1)
    {F : Y ⟶ X} (hF : B.Regular A F)

theorem square (v : P.ClosedReal ⊤ 2) :
    (line B).drClass ⊤ 2 ((line A).pullCycle (F:=F) (line B) hF ⊤ 2
      (P.pullCycle (F:=𝟙 X) (line A) (Atlas.identity A) ⊤ 2 v)) =
    (line B).drClass ⊤ 2 (Q.pullCycle (F:=𝟙 Y) (line B) (Atlas.identity B) ⊤ 2
      (P.pullCycle (F:=F) Q hF ⊤ 2 v)) := by
  apply (deRhamTwo (X:=Y) (line B)).injective
  let v' := P.pullCycle (F:=𝟙 X) (line A) (Atlas.identity A) ⊤ 2 v
  have e := (line A).deRhamTwo_natural (F:=F) (line B) hF ((line A).drClass ⊤ 2 v')
  have f := P.deRhamTwo_natural (F:=F) Q hF (P.drClass ⊤ 2 v)
  have t := transfer_class (P:=P) (X:=X) v
  have u := transfer_class (P:=Q) (X:=Y) (P.pullCycle (F:=F) Q hF ⊤ 2 v)
  exact e.trans ((congrArg (pullConstant F ℝ 2) t).trans (f.symm.trans u.symm))


end ANNS.ChapterIII.ComplexGeometry.CurveMass