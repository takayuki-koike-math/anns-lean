module

public import ANNS.ChapterIII.TotalForms
public import ANNS.ChapterIII.TotalFormDegree

/-! # ANNS III.2.124. Canonical projection onto a bidegree and the finite sum on each total degree -/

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

open Set.powersetCard
variable {n p q : ℕ}

open TensorProduct
variable {M : Type} [AddCommGroup M] [Module ℂ M] {r : ℕ}

def pick (p q : ℕ) : Module.End ℂ (Field M n) where
  toFun z := ∑ J : Index p n, ∑ K : Index q n, readCoeff J K z ⊗ₜ[ℂ] monomial J K
  map_add' u v := by simp only [map_add,add_tmul,Finset.sum_add_distrib]
  map_smul' c u := by simp only [RingHom.id_apply,map_smul,← smul_tmul',← Finset.smul_sum]

theorem pick_mem (p q : ℕ) (z : Field M n) : pick p q z ∈ forms M n p q :=
  Submodule.sum_mem _ fun _ _ ↦ Submodule.sum_mem _ fun _ _ ↦ pure_mem _ _ _

theorem pick_self {z : Field M n} (hz : z ∈ forms M n p q) : pick p q z = z :=
  formula_93 hz

theorem pick_other {a b : ℕ} (he : (p,q) ≠ (a,b)) {z : Field M n}
    (hz : z ∈ forms M n a b) : pick p q z = 0 := by
  change (∑ J : Index p n, ∑ K : Index q n, readCoeff J K z ⊗ₜ[ℂ] monomial J K) = 0
  refine Finset.sum_eq_zero fun J _ ↦ Finset.sum_eq_zero fun K _ ↦ ?_
  rw [LinearMap.mem_ker.mp (outside_degree he J K hz),zero_tmul]

open TopologicalSpace WithFrame WithFrame.Connection

theorem pick_sum {U : Opens (H n)} {k : ℕ} {z : Local U} (hz : z ∈ totalDegree U k) :
    ∑ i : Fin (k+1), pick i.val (k-i.val) z = z := by
  induction hz using Submodule.span_induction with
  | mem z h =>
    obtain ⟨p,q,hk,hz⟩ := h
    let j : Fin (k+1) := ⟨p,by omega⟩
    rw [Finset.sum_eq_single j]
    · change pick p (k-p) z = z
      rw [show k-p=q by omega]
      exact pick_self hz
    · intro i _ hij
      exact pick_other (fun e ↦ hij (Fin.ext (congrArg Prod.fst e))) hz
    · exact fun h ↦ (h (Finset.mem_univ j)).elim
  | zero => simp only [map_zero,Finset.sum_const_zero]
  | add _ _ _ _ hu hv => simp only [map_add,Finset.sum_add_distrib,hu,hv]
  | smul c _ _ hu => simp only [map_smul,← Finset.smul_sum,hu]

end ANNS.ChapterIII.Bidegree
