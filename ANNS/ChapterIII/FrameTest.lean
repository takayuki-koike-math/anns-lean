module

public import ANNS.ChapterIII.FrameExpansion
public import ANNS.ChapterIII.Dolbeault
public import ANNS.ChapterIII.ChainCoordinates

/-! # ANNS III.2.100. Testing a full exterior tensor on real frames and splitting the scalar derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

open TopologicalSpace Filter Set
open scoped ContDiff Topology TensorProduct

variable {Ω : Opens (H n)}

def ev (x : H n) : Field (Test Ω) n →ₗ[ℂ] Alg n :=
  (TensorProduct.lift (LinearMap.lsmul ℂ (Alg n) ∘ₗ
    (show Test Ω →ₗ[ℂ] ℂ from ⟨⟨fun φ ↦ φ x, fun _ _ ↦ rfl⟩,fun _ _ ↦ rfl⟩)))

theorem ev_simple (x : H n) (φ : Test Ω) (w : Alg n) :
    ev x (φ ⊗ₜ[ℂ] w) = φ x • w := rfl

theorem test_hol (x : H n) (φ : Test Ω) (i : Fin n) :
    partialOp (TestOp Ω) .hol i φ x = Wirtinger.D φ x (e i) := by
  change (1/2:ℂ) * (testDirection Ω (e i) φ x +
    -I * testDirection Ω (I • e i) φ x) = _
  rw [testDirection_eq,testDirection_eq,Wirtinger.D]
  ring

theorem test_anti (x : H n) (φ : Test Ω) (i : Fin n) :
    partialOp (TestOp Ω) .anti i φ x = Wirtinger.Db φ x (e i) := by
  change (1/2:ℂ) * (testDirection Ω (e i) φ x +
    I * testDirection Ω (I • e i) φ x) = _
  rw [testDirection_eq,testDirection_eq,Wirtinger.Db]
  ring

theorem test_expansion (x v : H n) (φ : Test Ω) :
    fderiv ℝ φ x v = ∑ i, (partialOp (TestOp Ω) .hol i φ x * evalOne v (letter .hol (e i)) +
      partialOp (TestOp Ω) .anti i φ x * evalOne v (letter .anti (e i))) := by
  rw [Jacobian.expansion (φ.contDiff.differentiable (by simp) x)]
  simp [test_hol,test_anti,hol,anti,e]

end ANNS.ChapterIII.Bidegree.Frame
