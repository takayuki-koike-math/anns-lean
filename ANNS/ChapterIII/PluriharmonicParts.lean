module

public import ANNS.ChapterIII.PluriharmonicLinear
public import ANNS.ChapterIII.DdcForms

/-! # ANNS III.2.75. Real and imaginary parts and the identification with the Dolbeault form on smooth functions. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E} {U : Set E} {n m : ℕ}

theorem real_part (z : ℂ) : (2:ℂ)⁻¹ * (z + conj z) = (z.re : ℂ) := by
  rw [Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

theorem At.re (h : At f x) : At (fun z ↦ ((f z).re : ℂ)) x := by
  apply ((h.add h.conjugate).smul (2:ℂ)⁻¹).congr
  exact Eventually.of_forall fun z ↦ real_part (f z)

theorem At.im (h : At f x) : At (fun z ↦ ((f z).im : ℂ)) x := by
  apply (h.smul (-I)).re.congr
  filter_upwards with z
  simp [mul_re]

theorem parts : At f x ↔
    At (fun z ↦ ((f z).re : ℂ)) x ∧ At (fun z ↦ ((f z).im : ℂ)) x := by
  refine ⟨fun h ↦ ⟨h.re,h.im⟩,fun h ↦ (h.1.add (h.2.smul I)).congr ?_⟩
  filter_upwards with z
  exact (congrArg (fun w : ℂ ↦ ((f z).re : ℂ) + w)
    (mul_comm I (↑(f z).im : ℂ))).trans (Complex.re_add_im (f z))

section Dolbeault

open Bidegree
open scoped TensorProduct

variable {Ω : TopologicalSpace.Opens (H n)} {p : H n}

theorem forms_iff (h : Scalar Ω) (hp : p ∈ Ω) :
    At h.val p ↔ evaluate Ω p (onForms Ω .hol (onForms Ω .anti (h ⊗ₜ[ℂ] 1))) = 0 := by
  rw [at_iff,ddbar_zero_iff h hp,and_iff_right ((scalar_smooth h hp).of_le (by simp))]

end Dolbeault

end ANNS.ChapterIII.Pluriharmonic
