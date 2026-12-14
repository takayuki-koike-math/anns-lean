module

public import ANNS.ChapterI.GreeneMetricChart
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! # The inverse Gram matrix computes the intrinsic energy of covectors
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

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open RiemannianDensity

def tangentFrame (L : Chart n ≃L[ℝ] H) (i : Fin n) := L (Pi.basisFun ℝ (Fin n) i)

theorem dual_gradient [CompleteSpace H] (L : Chart n ≃L[ℝ] H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A = Matrix.gram ℝ (tangentFrame L))
    (hp : A.PosDef) (α : H →L[ℝ] ℝ) :
    (InnerProductSpace.toDual ℝ H).symm α =
      ∑ i,∑ j,(A⁻¹ i j * α (tangentFrame L i)) • tangentFrame L j := by
  let v := tangentFrame L
  let w := ∑ i,∑ j,(A⁻¹ i j * α (v i)) • v j
  have he (k : Fin n) : inner ℝ w (v k) = α (v k) := by
    have h (j : Fin n) : inner ℝ (v j) (v k) = A j k := by rw [hA]; rfl
    unfold w
    simp only [sum_inner,real_inner_smul_left,h]
    have he (i : Fin n) : (∑ j,A⁻¹ i j * α (v i) * A j k) =
        α (v i) * (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
      rw [← Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),Matrix.mul_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp [he,Matrix.one_apply]
  apply ext_inner_right ℝ
  intro u
  obtain ⟨z,rfl⟩ := L.surjective u
  have eq : L z = ∑ i,z i • v i := map_basis_expansion L.toContinuousLinearMap z
  change _ = inner ℝ w (L z)
  rw [InnerProductSpace.toDual_symm_apply,eq]
  simp only [inner_sum,real_inner_smul_right,he,map_sum,map_smul,smul_eq_mul]

theorem dual_energy [CompleteSpace H] (L : Chart n ≃L[ℝ] H)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A = Matrix.gram ℝ (tangentFrame L))
    (hp : A.PosDef) (α β : H →L[ℝ] ℝ) :
    β ((InnerProductSpace.toDual ℝ H).symm α) =
      ∑ i,∑ j,A⁻¹ i j * α (tangentFrame L i) * β (tangentFrame L j) := by
  rw [dual_gradient L hA hp]
  simp only [map_sum,map_smul,smul_eq_mul]

end ANNS.GreeneWu
