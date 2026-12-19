module

public import ANNS.ChapterIII.SmoothDualMatrix
public import ANNS.ChapterIII.LocalFormSmooth

/-! # ANNS III.2.105. Smooth dependence on the Hermitian matrix -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.FiberHodge

open Complex ComplexTangent ExteriorAlgebra OneOne
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct ComplexOrder Matrix
open WithFrame WithFrame.Connection.Radial Set.powersetCard

variable {n p q k l r m : ℕ} {S T : Idx n} {v w u : Alg n} {i j : Fin (n+n)}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {F : E → Mat n}

theorem SmoothAt.back_coeff (h : SmoothAt F x) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) :
    ContDiffAt ℝ ∞ (fun y ↦ d (back (F y) v)) x := by
  have he (s : Side) (i j : Fin n) :
      ContDiffAt ℝ ∞ (fun y ↦ Bidegree.block (F y) s i j) x := by
    cases s
    · exact h i j
    · exact Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp _ (h i j)
  revert d
  refine basis_induction (fun w ↦ ∀ d : Alg n →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun y ↦ d (back (F y) w)) x) ?_ ?_ ?_ ?_ v
  · intro d
    simp only [map_one]
    exact contDiffAt_const
  · intro a b ha hb d
    simp only [map_add]
    exact (ha d).add (hb d)
  · intro c a ha d
    simp only [map_smul,smul_eq_mul]
    exact contDiffAt_const.mul (ha d)
  · intro s i a ha d
    simp only [map_mul,back_basis,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
    exact ContDiffAt.sum fun j _ ↦
      (he s i j).mul (ha (d.comp (LinearMap.mulLeft ℂ (basisGen s j))))

def SmoothSymbol (P : Mat n → Module.End ℂ (Alg n)) : Prop :=
  ∀ A : Entries n,(Matrix.of A).PosDef → ∀ v : Alg n,∀ d : Alg n →ₗ[ℂ] ℂ,
    ContDiffAt ℝ ∞ (fun y : Entries n ↦ d (P (Matrix.of y) v)) A

theorem smooth_hodge : SmoothSymbol (metricHodge (n := n)) := by
  intro A h v d
  simp only [metricHodge_apply,map_smul,smul_eq_mul]
  exact (smooth_of A).det.mul (((smooth_of A).dual h).back_coeff v (d.comp (hodge n)))

theorem smooth_lefschetz : SmoothSymbol (wedgeOp (n := n)) := by
  intro A _ v d
  simp only [wedgeOp_apply,ppForm,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
    ((smooth_of A) i j).mul contDiffAt_const

variable {P Q : Mat n → Module.End ℂ (Alg n)}

theorem expand (P : Module.End ℂ (Alg n)) (v : Alg n) (d : Alg n →ₗ[ℂ] ℂ) :
    d (P v) = ∑ S,(exteriorBasis n).coord S v * d (P (blade S)) := by
  conv_lhs => rw [← (exteriorBasis n).sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,Module.Basis.coord_apply,blade]

theorem SmoothSymbol.mul (hp : SmoothSymbol P) (hq : SmoothSymbol Q) :
    SmoothSymbol (fun A ↦ P A * Q A) := by
  intro A ha v d
  simp only [mul_apply_eq_comp,expand (P _) (Q _ v) d]
  exact ContDiffAt.sum fun S _ ↦ (hq _ ha _ _).mul (hp _ ha _ _)

theorem smooth_inverse : SmoothSymbol (inverseStar (n := n)) :=
  (smooth_hodge.mul smooth_hodge).mul smooth_hodge

theorem smooth_lower : SmoothSymbol (lower (n := n)) :=
  (smooth_inverse.mul smooth_lefschetz).mul smooth_hodge

end ANNS.ChapterIII.Bidegree.FiberHodge
