module

public import ANNS.ChapterIII.DecomposeExactOneOne

/-! # ANNS III.2.118. The two primitives and the real normalization i∂∂̄ Im ψ -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Potentials

variable {E F G L : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] [AddCommGroup L] [Module ℂ L]

theorem mixed (P : E →ₗ[ℂ] F) (Q : E →ₗ[ℂ] G) (S : F →ₗ[ℂ] L) (T : G →ₗ[ℂ] L)
    (a : E →ₗ⋆[ℂ] E) (b : F →ₗ⋆[ℂ] G)
    (cross : ∀ x, T (Q x) + S (P x) = 0)
    (refl : ∀ x y, Q x = b y → P (a x) = y)
    {x y z} (hx : ∃ f, Q f = b x) (hy : ∃ f, Q f = y) (he : z = S x + T y) :
    ∃ f, z = T (Q f) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  refine ⟨v - a u,?_⟩
  rw [map_sub,map_sub,hv,eq_neg_of_add_eq_zero_left (cross (a u)),refl _ _ hu,
    sub_neg_eq_add,add_comm,he]

open Complex

def imaginary (a : E →ₗ⋆[ℂ] E) (u : E) := (-I / 2) • (u - a u)

theorem imaginary_real (a : E →ₗ⋆[ℂ] E) (u : E) (ha : a (a u) = u) :
    a (imaginary a u) = imaginary a u := by
  rw [imaginary,map_smulₛₗ,map_sub,ha,← neg_sub u,smul_neg,← neg_smul]
  simp [neg_div,map_ofNat]

theorem real_potential (T : E →ₗ[ℂ] L) (a : E →ₗ⋆[ℂ] E) (b : L →ₗ⋆[ℂ] L) (u : E)
    (ha : a (a u) = u) (hs : b (T u) = - T (a u)) (h : b (T u) = T u) :
    a (imaginary a u) = imaginary a u ∧ T u = I • T (imaginary a u) := by
  refine ⟨imaginary_real a u ha,?_⟩
  have e := neg_eq_iff_eq_neg.mp (hs.symm.trans h)
  rw [imaginary,map_smul,map_sub,e,sub_neg_eq_add,← two_smul ℂ,smul_smul,smul_smul]
  rw [mul_assoc,show I * (-I / 2 * 2) = 1 by rw [div_mul_cancel₀ _ two_ne_zero,mul_neg,I_mul_I,neg_neg],one_smul]

end Potentials

end ANNS.ChapterIII.LocalDolbeault
