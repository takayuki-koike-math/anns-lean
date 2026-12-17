module

public import ANNS.ChapterIII.HolomorphicJacobian
public import ANNS.ChapterIII.JetCorrection
public import ANNS.ChapterIII.LeviPair

/-! # ANNS III.1, pp.366–367. Both Wirtinger chain rules for arbitrary real differentials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Jacobian

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n m k : ℕ} {F : H n → H m} {G : H m → H k} {g : H m → ℂ} {x : H n}

theorem Db_scale {y : H m} (_hg : DifferentiableAt ℝ g y) (v : H m) (z : ℂ) :
    Db g y (z • v) = conj z * Db g y v := Levi.Db_smul g y v z

theorem expansion {y : H m} (hg : DifferentiableAt ℝ g y) (v : H m) :
    fderiv ℝ g y v = ∑ i, (D g y (e i) * v i + Db g y (e i) * conj (v i)) := by
  conv_lhs => rw [← NormalCoordinates.coordinates_sum v,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_deriv,D_smul,Db_scale hg,mul_comm (v i),mul_comm (conj (v i))]

theorem chain_real (hg : DifferentiableAt ℝ g (F x)) (hf : DifferentiableAt ℝ F x)
    (v : H n) : fderiv ℝ (g ∘ F) x v =
    ∑ i, (D g (F x) (e i) * fderiv ℝ (fun y ↦ F y i) x v +
      Db g (F x) (e i) * fderiv ℝ (fun y ↦ conj (F y i)) x v) := by
  rw [fderiv_comp x hg hf,ContinuousLinearMap.comp_apply,expansion hg]
  apply Finset.sum_congr rfl
  intro i _
  have hi := (differentiableAt_pi.mp hf i)
  have he : fderiv ℝ (fun y ↦ conj (F y i)) x =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (fun y ↦ F y i) x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hi.hasFDerivAt).fderiv
  rw [he,fderiv_apply hf i]
  rfl

theorem formula_121 (hg : DifferentiableAt ℝ g (F x)) (hf : DifferentiableAt ℝ F x)
    (j : Fin n) : D (g ∘ F) x (e j) =
    ∑ i, (D g (F x) (e i) * D (fun y ↦ F y i) x (e j) +
      Db g (F x) (e i) * D (fun y ↦ conj (F y i)) x (e j)) := by
  rw [D,chain_real hg hf,chain_real hg hf,Finset.mul_sum,← Finset.sum_sub_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [D]
  ring

theorem formula_122 (hg : DifferentiableAt ℝ g (F x)) (hf : DifferentiableAt ℝ F x)
    (j : Fin n) : Db (g ∘ F) x (e j) =
    ∑ i, (D g (F x) (e i) * Db (fun y ↦ F y i) x (e j) +
      Db g (F x) (e i) * Db (fun y ↦ conj (F y i)) x (e j)) := by
  rw [Db,chain_real hg hf,chain_real hg hf,Finset.mul_sum,← Finset.sum_add_distrib,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Db]
  ring

end ANNS.ChapterIII.Jacobian
