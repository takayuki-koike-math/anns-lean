module

public import ANNS.ChapterIII.RealHermitian
public import ANNS.ChapterI.RiemannianGramDensity

/-! # ANNS III.2.154. Metric frames in the real charts of a complex manifold -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.RealModel

open ANNS.RiemannianDensity Bundle ComplexGeometry
open scoped Bundle ContDiff Manifold Topology
set_option synthInstance.maxHeartbeats 380000
set_option synthInstance.maxSize 65536
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} (d : A.Pure n)

section
variable [ChartedSpace (R n) X] [IsManifold 𝓘(ℝ,R n) ∞ X]

def fromFrame (n : ℕ) [ChartedSpace (R n) X] [IsManifold 𝓘(ℝ,R n) ∞ X] (x : X) :
    R n ≃L[ℝ] V n x :=
  ((trivializationAt (R n) (V n) x).continuousLinearEquivAt ℝ x
    (FiberBundle.mem_baseSet_trivializationAt _ _ x)).symm

variable [RiemannianBundle (V n (X:=X))]

theorem fromFrame_apply (x : X) (i : Fin (2*n)) :
    fromFrame n x (Pi.basisFun ℝ _ i) =
      frame (trivializationAt (R n) (V n) x) x i := by
  have h := FiberBundle.mem_baseSet_trivializationAt (R n) (V n) x
  unfold fromFrame frame
  rw [Trivialization.continuousLinearEquivAt_symm_apply,
    (trivializationAt (R n) (V n) x).symmₗ_apply (R:=ℝ) h]

end

theorem fromFrame_J (x : X) (u : R n) :
    letI := charted d
    letI := real d
    fromFrame n x (J n u) = rot n x (fromFrame n x u) := by
  let := charted d
  let := real d
  let t := trivializationAt (R n) (V n) x
  have h := FiberBundle.mem_baseSet_trivializationAt (R n) (V n) x
  have he (w : V n x) : (fromFrame n x).symm w = t.continuousLinearMapAt ℝ x w := by
    rw [t.continuousLinearMapAt_apply_of_mem ℝ h]
    rfl
  have k (w : V n x) : (fromFrame n x).symm (rot n x w) = J n ((fromFrame n x).symm w) := by
    rw [he,he]
    exact frame_rotate d x x (d.mem x) w
  apply (fromFrame n x).symm.injective
  rw [k,(fromFrame n x).symm_apply_apply,(fromFrame n x).symm_apply_apply]

end ANNS.ChapterIII.QConvexity.RealModel
