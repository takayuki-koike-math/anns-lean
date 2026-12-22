module

public import ANNS.ChapterIII.RealTangentFrame
public import ANNS.ChapterIII.HessianFrames
public import ANNS.ChapterI.GreeneDualEnergy

/-! # ANNS III.2.154. Two real frames with the same Gram matrix -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2320000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.GreeneWu ANNS.RiemannianDensity Bundle ComplexGeometry
open scoped Bundle ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

open ANNS.GreeneWu.Beltrami

section
variable [ChartedSpace (R n) X] [IsManifold 𝓘(ℝ,R n) ∞ X]
    [RiemannianBundle (V n (X:=X))]

theorem center_gram (x : X) :
    gram (2*n) x (chartAt (R n) x x) = Matrix.gram ℝ (tangentFrame (fromFrame n x)) := by
  rw [gram,(chartAt (R n) x).left_inv (mem_chart_source _ _)]
  have h : tangentFrame (fromFrame n x) = frame (trivializationAt (R n) (V n) x) x :=
    funext (fromFrame_apply x)
  rw [h]
  rfl
end

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

theorem turned_gram (S : R n ≃L[ℝ] Y)
    (e : ∀ u v, inner ℝ (S (J n u)) (S (J n v)) = inner ℝ (S u) (S v)) :
    Matrix.gram ℝ (tangentFrame ((turn n).trans S)) = Matrix.gram ℝ (tangentFrame S) := by
  ext i j
  rw [Matrix.gram_apply,Matrix.gram_apply]
  simp only [tangentFrame,ContinuousLinearEquiv.trans_apply,turn_apply,
    map_neg,inner_neg_left,inner_neg_right,neg_neg,e]

theorem preserved (x : X) :
    letI := charted d
    letI := real d
    ∀ [RiemannianBundle (V n (X:=X))],
    (∀ u v : V n x, inner ℝ (rot n x u) (rot n x v) = inner ℝ u v) →
    ∀ u v, inner ℝ (fromFrame n x (J n u)) (fromFrame n x (J n v)) =
      inner ℝ (fromFrame n x u) (fromFrame n x v) := by
  let := charted d
  let := real d
  intro _ h u v
  rw [fromFrame_J d,fromFrame_J d,h]

end ANNS.ChapterIII.QConvexity.RealModel
