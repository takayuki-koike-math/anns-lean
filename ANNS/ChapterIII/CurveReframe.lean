module

public import ANNS.ChapterIII.KodairaExactConverse
public import ANNS.ChapterIII.CurvePositiveReference

/-! # ANNS v1.2 p.516. Comparison of forms written in frames of L, L^r and the factor F -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.CurveIntegration

open ComplexTangent Atlas HolBundle HolBundle.Presentation
open Bidegree Bidegree.WithFrame Bidegree.WithFrame.Connection
open Plurisubharmonic Plurisubharmonic.Strict
open KodairaEmbedding KodairaEmbedding.RootForms KodairaEmbedding.MetricTransfer
open HolBundle.Presentation.Hodge
open scoped ContDiff

variable {X : Type} [TopologicalSpace X] {A : Atlas X}
    (K L : HolBundle.Object A 1) {x : X} {m n : ℕ}


theorem reframe_self (v : L.data.RealForms ⊤ 2) : reframe L L v = v := by
  apply real_ext
  intro a y ha _
  have he := L.data.pullReal_at (X:=TopCat.of X) (Y:=TopCat.of X) L.data
    (F:=𝟙 (TopCat.of X)) (Atlas.identity A) v a a ha ha trivial
  refine he.trans ?_
  change Bidegree.back (Jacobian.hol (a.coords a) (a.e y)) (realAt v a y) = _
  rw [a.coords_self ha,back_one]

theorem reframe_trans (M : HolBundle.Object A 1) (v : K.data.RealForms ⊤ 2) :
    reframe L M (reframe K L v) = reframe K M v :=
  reframe_pull (K:=L) (L:=M) K (F:=𝟙 (TopCat.of X)) (Atlas.identity A) _

theorem reframe_smul (s : ℝ) (v : K.data.RealForms ⊤ 2) :
    reframe K L (s • v) = s • reframe K L v :=
  map_smul (K.data.pullReal (X:=TopCat.of X) (Y:=TopCat.of X) L.data
    (F:=𝟙 (TopCat.of X)) (Atlas.identity A) ⊤ 2) s v

theorem reframe_zero : reframe K L 0 = 0 :=
  map_zero (K.data.pullReal (X:=TopCat.of X) (Y:=TopCat.of X) L.data
    (F:=𝟙 (TopCat.of X)) (Atlas.identity A) ⊤ 2)

/-- Express the equality with the displays on the other side. -/
theorem reframe_eq {v : K.data.RealForms ⊤ 2} {w : L.data.RealForms ⊤ 2} {s : ℝ}
    (he : reframe K L v = s • w) : v = s • reframe L K w := by
  have h := congrArg (reframe L K) he
  rw [reframe_trans,reframe_self,reframe_smul] at h
  exact h

end ANNS.ChapterIII.ComplexGeometry.CurveIntegration
