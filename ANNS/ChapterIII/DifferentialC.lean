module

public import ANNS.ChapterIII.Dolbeault
public import ANNS.ChapterIII.ExteriorConjugation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # ANNS III.1.11. The normalization and the identity for d dᶜ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open TensorProduct
variable {M : Type} [AddCommGroup M] [Module ℂ M]

def dcScale : ℂ := 1 / (4 * (Real.pi:ℂ) * I)

theorem dcScale_eq : dcScale = -I / (4 * (Real.pi:ℂ)) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [dcScale]
  field_simp
  simp

theorem dcScale_bar : conj dcScale = -dcScale := by
  simp [dcScale_eq,map_ofNat,neg_div]

def d (R : H n → Module.End ℂ M) : Module.End ℂ (Field M n) :=
  derivative R .hol + derivative R .anti

def dc (R : H n → Module.End ℂ M) : Module.End ℂ (Field M n) :=
  dcScale • (derivative R .hol - derivative R .anti)

theorem ddc_eq {R : H n → Module.End ℂ M}
    (hm : ∀ u v a, R u (R v a) = R v (R u a)) (w : Field M n) :
    d R (dc R w) = (I / (2 * (Real.pi:ℂ))) • derivative R .hol (derivative R .anti w) := by
  obtain ⟨h₁,h₂,h₃⟩ := double_complex hm w
  have hh := eq_neg_of_add_eq_zero_right h₃
  have hc : dcScale * (-2) = I / (2 * (Real.pi:ℂ)) := by rw [dcScale_eq]; ring
  rw [← hc,mul_smul,dc,LinearMap.smul_apply,map_smul]
  simp only [d,LinearMap.add_apply,LinearMap.sub_apply,map_sub,h₁,h₂,hh]
  module

theorem ddc_forms {Ω : Opens (H n)} (w : Field (Scalar Ω) n) :
    d (direction Ω) (dc (direction Ω) w) =
      (I / (2 * (Real.pi:ℂ))) • onForms Ω .hol (onForms Ω .anti w) :=
  ddc_eq (direction_comm Ω) w

theorem ddc_currents {Ω : Opens (H n)} (w : Field (Current Ω) n) :
    d (currentDirection Ω) (dc (currentDirection Ω) w) =
      (I / (2 * (Real.pi:ℂ))) • onCurrents Ω .hol (onCurrents Ω .anti w) :=
  ddc_eq (current_comm Ω) w

end ANNS.ChapterIII.Bidegree
