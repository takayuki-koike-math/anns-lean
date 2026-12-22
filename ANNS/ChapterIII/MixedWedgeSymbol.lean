module

public import ANNS.ChapterIII.SmallHermitianCutoffs

/-! # ANNS III.2.107. Adjoints and anticommutation of exterior symbols for an arbitrary covector -/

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

open Matrix

open WithFrame.Connection

def slot (t : Side) (j : Fin n) : Fin (n+n) :=
  match t with
  | .hol => hol j
  | .anti => anti j

theorem covector_slot (t : Side) (j : Fin n) :
    covector (slot t j) = basisGen t j := by
  cases t
  · exact covector_hol j
  · exact covector_anti j

theorem anticomm_slot (t : Side) (i j : Fin n) (v : Alg n) :
    insertAt (slot t i) (create (slot t j) v) =
      (if i = j then v else 0) - create (slot t j) (insertAt (slot t i) v) := by
  cases t
  · exact ch_eh _ _ _
  · exact ca_ea _ _ _

def symbolPlus (t : Side) (a : H n) : Module.End ℂ (Alg n) :=
  ∑ j, a j • create (slot t j)

def symbolMinus (t : Side) (a : H n) : Module.End ℂ (Alg n) :=
  ∑ j, conj (a j) • insertAt (slot t j)

theorem adjoint_symbol (t : Side) (a : H n) :
    Adjoint (symbolPlus t a) (symbolMinus t a) :=
  Adjoint.sum _ fun j ↦ (adjoint_create _).smul (a j)

theorem symbolPlus_apply (t : Side) (a : H n) (v : Alg n) :
    symbolPlus t a v = ∑ j, a j • (basisGen t j * v) := by
  simp only [symbolPlus,LinearMap.sum_apply,LinearMap.smul_apply,create_apply,covector_slot]

theorem insert_symbol (t : Side) (a : H n) (i : Fin n) (v : Alg n) :
    insertAt (slot t i) (symbolPlus t a v) =
      a i • v - symbolPlus t a (insertAt (slot t i) v) := by
  simp only [symbolPlus,LinearMap.sum_apply,LinearMap.smul_apply,map_sum,map_smul,anticomm_slot,
    smul_sub,Finset.sum_sub_distrib,smul_ite,smul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem symbol_anticommute (t : Side) (a : H n) (v : Alg n) :
    symbolMinus t a (symbolPlus t a v) + symbolPlus t a (symbolMinus t a v) =
      (∑ i, (‖a i‖^2 : ℝ) : ℝ) • v := by
  simp only [symbolMinus,LinearMap.sum_apply,LinearMap.smul_apply,insert_symbol,smul_sub,
    Finset.sum_sub_distrib,map_sum,map_smul,sub_add_cancel,smul_smul,Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.coe_smul]

end ANNS.ChapterIII.Bidegree.FiberHodge
