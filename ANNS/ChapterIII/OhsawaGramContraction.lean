module

public import ANNS.ChapterIII.OhsawaRealMetric

/-! # ANNS III.2.193(i). Contraction in a real frame orthogonal with squared lengths two. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

open ComplexTangent ComplexGeometry Filter Set Bundle Bornology Manifold
open QConvexity.RealModel OneOne
open Fundamental.Metric
open scoped ContDiff Manifold Topology Bundle InnerProductSpace ComplexOrder ComplexConjugate
set_option synthInstance.maxHeartbeats 430000
set_option synthInstance.maxSize 65536
set_option maxRecDepth 4800
set_option backward.defeqAttrib.useBackward true
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
local notation "T" => 𝓘(ℝ,R n)
open scoped Matrix
open Bidegree.FiberHodge Plurisubharmonic Plurisubharmonic.Chain Jet
open ANNS.GreeneWu ANNS.GreeneWu.Beltrami
variable {G M : OneOne.Mat n}

variable {m : ℕ}
local notation "S" => ANNS.EllipticLocal.Chart m

theorem inverse_twice (D Z : Matrix (Fin m) (Fin m) ℝ)
    (h : Z * D * Zᵀ = (2:ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) :
    Zᵀ * Z = (2:ℝ) • D⁻¹ := by
  have e : Z * D * ((2:ℝ)⁻¹ • Zᵀ) = 1 := by
    rw [Matrix.mul_smul,h,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have t : D⁻¹ = (2:ℝ)⁻¹ • (Zᵀ * Z) := by
    apply Matrix.inv_eq_left_inv
    rw [← Matrix.smul_mul,Matrix.mul_assoc]
    exact mul_eq_one_comm.mp e
  rw [t,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem cross_expansion {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : S ≃L[ℝ] Y) (u v : S) :
    ⟪L u,L v⟫_ℝ =
      ∑ j, (∑ i, u i * Matrix.gram ℝ (tangentFrame L) i j) * v j := by
  let e := Pi.basisFun ℝ (Fin m)
  have ru : (∑ i, u i • e i) = u := e.sum_repr u
  have rv : (∑ j, v j • e j) = v := e.sum_repr v
  conv_lhs => rw [← ru,← rv]
  simp only [map_sum,map_smul,inner_sum,sum_inner,real_inner_smul_left,real_inner_smul_right,
    Matrix.gram_apply,tangentFrame,e]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.mul_sum,mul_comm]

theorem twice_contraction {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (L : S ≃L[ℝ] Y) (v : Fin m → S)
    (h : ∀ i j, ⟪L (v i),L (v j)⟫_ℝ = if i = j then 2 else 0)
    (B : S →L[ℝ] S →L[ℝ] ℝ) :
    (∑ k, B (v k) (v k)) = 2 * contraction ((Matrix.gram ℝ (tangentFrame L))⁻¹) B := by
  let Z : Matrix (Fin m) (Fin m) ℝ := Matrix.of v
  have a : Z * Matrix.gram ℝ (tangentFrame L) * Zᵀ =
      (2:ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply,Matrix.mul_apply,Z,Matrix.of_apply,← cross_expansion,h,
      Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero]
  have d := inverse_twice _ _ a
  have e (i j) : ∑ k, v k i * v k j =
      ((2:ℝ) • (Matrix.gram ℝ (tangentFrame L))⁻¹) i j := by
    rw [← d,Matrix.mul_apply]
    rfl
  rw [contraction_eq B v e]
  simp only [contraction,Matrix.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

end ANNS.ChapterIII.Ohsawa.Hartogs


