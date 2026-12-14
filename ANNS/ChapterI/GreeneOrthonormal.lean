module

public import ANNS.ChapterI.GreeneHarmonicEmbedding
public import ANNS.ChapterI.HodgeLaplacian
public import ANNS.ChapterI.HodgeFormalAdjunction
public import ANNS.ChapterI.ManifoldSmoothExterior
public import ANNS.ChapterI.BundleLocallyConstantConnection

/-! # The cometric as the sum of orthonormal coordinate products
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

open Module
open scoped RealInnerProductSpace ComplexConjugate
variable {n p : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

theorem dual_sum (b : OrthonormalBasis (Fin n) ℝ H) (α β : H →L[ℝ] ℝ) :
    ∑ i,α (b i) * β (b i) = β ((InnerProductSpace.toDual ℝ H).symm α) := by
  let a := (InnerProductSpace.toDual ℝ H).symm α
  let d := (InnerProductSpace.toDual ℝ H).symm β
  have h (x) : ⟪a,x⟫ = α x := InnerProductSpace.toDual_symm_apply
  have e (x) : ⟪d,x⟫ = β x := InnerProductSpace.toDual_symm_apply
  change _ = β a
  rw [← e a,real_inner_comm,← b.sum_inner_mul_inner a d]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h,real_inner_comm,e]

theorem dual_square (b : OrthonormalBasis (Fin n) ℝ H) (α : H →L[ℝ] ℝ) :
    ∑ i,α (b i)^2 = ‖α‖^2 := by
  simp_rw [sq,dual_sum]
  rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (y := α),real_inner_self_eq_norm_sq,
    LinearIsometryEquiv.norm_map,sq]

/-- Express an orthonormal basis of the tangent space in a coordinate frame. -/
def pulledBasis (b : OrthonormalBasis (Fin n) ℝ H) (S : Chart n ≃L[ℝ] H) :
    Hodge.Frame n := b.toBasis.map S.symm.toLinearEquiv

omit [CompleteSpace H] in
theorem pulledBasis_apply (b : OrthonormalBasis (Fin n) ℝ H) (S : Chart n ≃L[ℝ] H)
    (i : Fin n) : pulledBasis b S i = S.symm (b i) := rfl

theorem inverse_frame (b : OrthonormalBasis (Fin n) ℝ H)
    (S : Chart n ≃L[ℝ] H) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A = Matrix.gram ℝ (tangentFrame S)) (hp : A.PosDef) (i j : Fin n) :
    ∑ l,pulledBasis b S l i * pulledBasis b S l j = A⁻¹ i j := by
  let α (i : Fin n) := (ContinuousLinearMap.proj i : Chart n →L[ℝ] ℝ).comp S.symm.toContinuousLinearMap
  have he (i k : Fin n) : α i (tangentFrame S k) = if i = k then 1 else 0 := by
    simp [α,tangentFrame,Pi.single_apply]
  change ∑ l,α i (b l) * α j (b l) = _
  rw [dual_sum,dual_energy S hA hp]
  simp [he,mul_ite]

end ANNS.GreeneWu
