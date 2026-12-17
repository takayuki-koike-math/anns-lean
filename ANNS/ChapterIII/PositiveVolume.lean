module

public import ANNS.ChapterIII.PositiveWedge

/-! # ANNS III.1.5. The standard positive top form is nonzero -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent Matrix Positivity
open scoped Matrix ComplexOrder
open scoped TensorProduct

variable {n p q : ℕ}

theorem ordered_basis (n : ℕ) :
    Fin.append (letter .hol ∘ Pi.basisFun ℂ (Fin n)) (letter .anti ∘ Pi.basisFun ℂ (Fin n)) =
      Pi.basisFun ℂ (Fin (n+n)) := by
  funext i j
  let e : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  simp only [Pi.basisFun_apply,Pi.single_apply,e.injective.eq_iff]
  cases i <;> cases j <;>
    simp only [e,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
      Fin.append_left,Fin.append_right,Function.comp_apply,letter,LinearMap.coe_mk,
      AddHom.coe_mk,Pi.basisFun_apply,Pi.single_apply,Pi.zero_apply,Sum.inl.injEq,
      Sum.inr.injEq,reduceCtorEq,ite_false]

theorem volume_basis (n : ℕ) :
    volume n = (I ^ (n*n)) • ιMulti ℂ (n+n) (Pi.basisFun ℂ (Fin (n+n))) := by
  rw [volume,pair,basis_conj,word,word,ιMulti_mul_ιMulti,ordered_basis]

theorem volume_ne_zero (n : ℕ) : volume n ≠ 0 := by
  rw [volume_basis]
  refine smul_ne_zero (pow_ne_zero _ I_ne_zero) ?_
  let b := Pi.basisFun ℂ (Fin (n+n))
  intro hz
  have he : exteriorPower.ιMulti ℂ (n+n) b = 0 := Subtype.ext hz
  have hd := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) he
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    Module.Basis.det_self,map_zero] at hd
  exact one_ne_zero hd

theorem volume_injective (n : ℕ) : Function.Injective (fun c : ℂ ↦ c • volume n) := by
  intro c d h
  change c • volume n = d • volume n at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul,h,sub_self] :
    (c-d) • volume n = 0)).resolve_right (volume_ne_zero n))

end ANNS.ChapterIII.Bidegree
