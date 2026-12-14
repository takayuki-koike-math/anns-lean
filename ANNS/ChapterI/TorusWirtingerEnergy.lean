module

public import ANNS.ChapterI.TorusIntegrationByParts
public import ANNS.ChapterI.ComplexTorusCoordinates

/-! # I.8.38(iii): the factor-four energy identity on actual torus Haar L2

The real and imaginary directions are the actual complex coordinate vectors.
The negative Laplacian and d-bar are descended classical derivatives.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
open Set Function MeasureTheory

namespace ANNS.TorusWirtinger
open TorusSmooth WeakWirtinger
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def realVector {n : ℕ} (j : Fin n) : Fin (2*n) → ℝ :=
  ComplexTorus.coordinates n (realDirection j)

def imagVector {n : ℕ} (j : Fin n) : Fin (2*n) → ℝ :=
  ComplexTorus.coordinates n (imagDirection j)

def dbar {n : ℕ} (j : Fin n) (f : space (2*n)) : space (2*n) :=
  (1/2 : ℂ) • (derivative (realVector j) f+Complex.I • derivative (imagVector j) f)

def del {n : ℕ} (j : Fin n) (f : space (2*n)) : space (2*n) :=
  (1/2 : ℂ) • (derivative (realVector j) f-Complex.I • derivative (imagVector j) f)

def negativeLaplacian {n : ℕ} (f : space (2*n)) : space (2*n) :=
  -∑ j : Fin n,(derivative (realVector j) (derivative (realVector j) f)+
    derivative (imagVector j) (derivative (imagVector j) f))

theorem del_dbar {n : ℕ} (j : Fin n) (f : space (2*n)) :
    (4 : ℂ) • del j (dbar j f)=
      derivative (realVector j) (derivative (realVector j) f)+
      derivative (imagVector j) (derivative (imagVector j) f) := by
  simp only [del,dbar,derivative_smul,derivative_add,smul_add,smul_smul]
  rw [derivative_comm (imagVector j) (realVector j)]
  module_nf
  simp [Complex.I_sq]

theorem negativeLaplacian_dbar {n : ℕ} (f : space (2*n)) :
    negativeLaplacian f= -∑ j : Fin n,(4 : ℂ) • del j (dbar j f) := by
  simp only [del_dbar,negativeLaplacian]

theorem del_adjoint {n : ℕ} (j : Fin n) (f g : space (2*n)) :
    inner ℂ (toL2 (2*n) (del j f)) (toL2 (2*n) g)=
      -inner ℂ (toL2 (2*n) f) (toL2 (2*n) (dbar j g)) := by
  simp only [del,dbar,map_smul,map_add,LinearMap.map_sub,
    inner_smul_left,inner_sub_left,inner_smul_right,inner_add_right,derivative_skew]
  simp only [starRingEnd_apply,star_div₀,star_one,star_ofNat,
    show star (Complex.I : ℂ) = -Complex.I from Complex.conj_I]
  ring

theorem energy_inner {n : ℕ} (f : space (2*n)) :
    inner ℂ (toL2 (2*n) (negativeLaplacian f)) (toL2 (2*n) f)=
      (4 : ℂ)*∑ j : Fin n,inner ℂ (toL2 (2*n) (dbar j f)) (toL2 (2*n) (dbar j f)) := by
  rw [negativeLaplacian_dbar]
  simp only [map_neg,map_sum,map_smul,inner_neg_left,sum_inner,inner_smul_left,
    map_ofNat,del_adjoint]
  simp only [mul_neg,Finset.sum_neg_distrib,neg_neg,Finset.mul_sum]

theorem energy_norm {n : ℕ} (f : space (2*n)) :
    inner ℂ (toL2 (2*n) (negativeLaplacian f)) (toL2 (2*n) f)=
      (4 : ℂ)*∑ j : Fin n,((‖toL2 (2*n) (dbar j f)‖^2 : ℝ) : ℂ) := by
  rw [energy_inner]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
  rfl

end ANNS.TorusWirtinger
