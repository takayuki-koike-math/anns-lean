module

public import ANNS.ChapterIII.PositiveWedge

/-! # ANNS III.1. Complex conjugation swaps the two exterior frames -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ExteriorAlgebra ComplexTangent
open scoped TensorProduct

variable {n p q : ℕ}

/-- Swap the two halves and conjugate all coefficients. -/
def exchange (n : ℕ) : Letters n →ₗ⋆[ℂ] Letters n where
  toFun z := Fin.append (fun i ↦ conj (z (Fin.natAdd n i)))
    (fun i ↦ conj (z (Fin.castAdd n i)))
  map_add' _ _ := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [Fin.append_left,Fin.append_right,Pi.add_apply,map_add]
  map_smul' _ _ := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [Fin.append_left,Fin.append_right,Pi.smul_apply,
      smul_eq_mul,map_mul]

theorem exchange_hol (v : H n) :
    exchange n (letter .hol v) = letter .anti (conj v) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [exchange,letter,LinearMap.coe_mk,AddHom.coe_mk,
    Fin.append_left,Fin.append_right,Pi.zero_apply,map_zero]; rfl

theorem exchange_anti (v : H n) :
    exchange n (letter .anti v) = letter .hol (conj v) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [exchange,letter,LinearMap.coe_mk,AddHom.coe_mk,
    Fin.append_left,Fin.append_right,Pi.zero_apply,map_zero]; rfl

private theorem lift_ring {M A : Type} [AddCommGroup M] [Module ℂ M] [Semiring A]
    [Algebra ℂ A] (L : M →ₗ[ℂ] A) (hl : ∀ x, L x * L x = 0) :
    ∃ F : ExteriorAlgebra ℂ M →+* A, (∀ x, F (ι ℂ x) = L x) ∧
      ∀ (a : ℂ) (x : ExteriorAlgebra ℂ M), F (a • x) = a • F x :=
  ⟨(ExteriorAlgebra.lift ℂ ⟨L,hl⟩).toRingHom, lift_ι_apply _ L hl,
    fun a x ↦ map_smul (ExteriorAlgebra.lift ℂ ⟨L,hl⟩) a x⟩

theorem bar_exists (n : ℕ) :
    ∃ f : Alg n →+* Alg n, (∀ z : Letters n, f (ι ℂ z) = ι ℂ (exchange n z)) ∧
      ∀ (a : ℂ) (x : Alg n), f (a • x) = conj a • f x := by
  let t : Letters n →ₗ⋆[ℂ] Alg n := (ι ℂ).comp (exchange n)
  have ht (z : Letters n) : t z * t z = 0 := ι_sq_zero _
  let h := Algebra.compHom_smul_def (Alg n) (starRingEnd ℂ)
  let _ : Algebra ℂ (Alg n) := Algebra.compHom (Alg n) (starRingEnd ℂ)
  let L : Letters n →ₗ[ℂ] Alg n := {
    toFun := t
    map_add' := map_add t
    map_smul' := fun a x ↦ (map_smulₛₗ t a x).trans (h a (t x)).symm }
  obtain ⟨F,hF,hS⟩ := lift_ring L ht
  exact ⟨F,hF,fun a x ↦ (hS a x).trans (h a (F x))⟩

def barAlg (n : ℕ) : Alg n →+* Alg n := (bar_exists n).choose

theorem barAlg_ι (v : Letters n) : barAlg n (ι ℂ v) = ι ℂ (exchange n v) :=
  (bar_exists n).choose_spec.1 v

theorem barAlg_smul (a : ℂ) (x : Alg n) : barAlg n (a • x) = conj a • barAlg n x :=
  (bar_exists n).choose_spec.2 a x

theorem exchange_twice (x : Letters n) : exchange n (exchange n x) = x := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp only [exchange,LinearMap.coe_mk,AddHom.coe_mk,
    Fin.append_left,Fin.append_right,starRingEnd_self_apply]

@[simp] theorem barAlg_twice (x : Alg n) : barAlg n (barAlg n x) = x := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,barAlg_smul,barAlg_smul,map_one,map_one,starRingEnd_self_apply]
  | ι v => rw [barAlg_ι,barAlg_ι,exchange_twice]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | add x y hx hy => rw [map_add,map_add,hx,hy]

end ANNS.ChapterIII.Bidegree
