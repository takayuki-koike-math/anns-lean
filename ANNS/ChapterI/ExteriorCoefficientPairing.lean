module

public import ANNS.ChapterI.ExteriorCoordinateOperators
public import Mathlib.Algebra.BigOperators.Fin

/-! # Hermitian coefficient pairing and exterior/contraction adjoints

The pairing is the ordinary alternating-form coefficient pairing, written
as the sum over all ordered tuples divided by p factorial. Repeated indices
automatically contribute zero. All signs come from actual alternating maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Function Module
open scoped Classical ComplexConjugate

namespace ANNS.ExteriorSymbol

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E)

def rawPair (p : ℕ) (a c : E [⋀^Fin p]→L[ℝ] ℂ) : ℂ :=
  ∑ t : Fin p → ι,a (b ∘ t)*conj (c (b ∘ t))

def coefficientPair (p : ℕ) (a c : E [⋀^Fin p]→L[ℝ] ℂ) : ℂ :=
  (p.factorial : ℂ)⁻¹*rawPair b p a c

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem basis_comp_insert {p : ℕ} (j : Fin (p+1)) (i : ι) (t : Fin p → ι) :
    b ∘ j.insertNth i t=j.insertNth (b i) (b ∘ t) := by
  funext k
  by_cases h : k=j
  · subst k; simp
  · obtain ⟨l,hl⟩ := Fin.exists_succAbove_eq h
    rw [← hl]
    simp

omit [FiniteDimensional ℝ E] [Fintype ι] in
theorem signed_insert_pair {p : ℕ} (j : Fin (p+1)) (i : ι) (t : Fin p → ι)
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (c : E [⋀^Fin (p+1)]→L[ℝ] ℂ) :
    ((-1 : ℤ)^j.val • a (j.removeNth (b ∘ j.insertNth i t)))*
        conj (c (b ∘ j.insertNth i t))=
      a (b ∘ t)*conj (contractionCLM (b i) p c (b ∘ t)) := by
  rw [basis_comp_insert,Fin.removeNth_insertNth]
  rw [show c (j.insertNth (b i) (b ∘ t))=
    (-1 : ℤ)^j.val • c (Matrix.vecCons (b i) (b ∘ t)) from
      c.toAlternatingMap.map_insertNth j (b i) (b ∘ t)]
  simp only [zsmul_eq_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,contraction_apply,
    map_mul,map_pow,map_neg,map_one]
  rw [mul_mul_mul_comm,← mul_pow]
  simp

omit [Fintype ι] in
theorem coordinateCovector_basis (i k : ι) : coordinateCovector b i (b k)=if k=i then 1 else 0 := by
  simp [coordinateCovector_apply,Finsupp.single_apply,eq_comm]

theorem rawPair_wedge_term {p : ℕ} (j : Fin (p+1)) (i : ι)
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (c : E [⋀^Fin (p+1)]→L[ℝ] ℂ) :
    (∑ t : Fin (p+1) → ι,((-1 : ℤ)^j.val •
      (coordinateCovector b i (b (t j)) • a (j.removeNth (b ∘ t))))*conj (c (b ∘ t)))=
      rawPair b p a (contractionCLM (b i) p c) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (p+1) ↦ ι) j).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,coordinateCovector_basis]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true,one_smul]
    exact Finset.sum_congr rfl (fun t _ ↦ signed_insert_pair b j i t a c)
  · intro k _ hk
    simp [hk]
  · simp

theorem rawPair_wedge {p : ℕ} (i : ι)
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (c : E [⋀^Fin (p+1)]→L[ℝ] ℂ) :
    rawPair b (p+1) (wedge (coordinateCovector b i) a) c=
      (p+1 : ℕ) • rawPair b p a (contractionCLM (b i) p c) := by
  unfold rawPair
  simp only [wedge_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  change (∑ j : Fin (p+1),∑ t : Fin (p+1) → ι,((-1 : ℤ)^j.val •
    (coordinateCovector b i (b (t j)) • a (j.removeNth (b ∘ t))))*conj (c (b ∘ t)))=_
  simp_rw [rawPair_wedge_term]
  simp [rawPair]

theorem coefficientPair_wedge {p : ℕ} (i : ι)
    (a : E [⋀^Fin p]→L[ℝ] ℂ) (c : E [⋀^Fin (p+1)]→L[ℝ] ℂ) :
    coefficientPair b (p+1) (wedge (coordinateCovector b i) a) c=
      coefficientPair b p a (contractionCLM (b i) p c) := by
  rw [coefficientPair,rawPair_wedge,coefficientPair,Nat.factorial_succ]
  have hp : (p.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hs : ((p+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  simp only [Nat.cast_mul,nsmul_eq_mul]
  field_simp

end ANNS.ExteriorSymbol
