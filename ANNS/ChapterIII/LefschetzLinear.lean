module

public import ANNS.ChapterIII.CoframeAdjoints
public import ANNS.ChapterIII.TypedPairStar
public import ANNS.ChapterIII.OmegaPower

/-! # ANNS III.2.105. The Lefschetz adjoint in a unitary coframe (Appendix p.903) -/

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

def wedgeOp (A : Mat n) : Module.End ℂ (Alg n) :=
  LinearMap.mulLeft ℂ (ppForm singleRow A)

theorem wedgeOp_apply (A : Mat n) (v : Alg n) :
    wedgeOp A v = ppForm singleRow A * v := rfl

def L (n : ℕ) := wedgeOp (1 : Mat n)

def Λ (n : ℕ) : Module.End ℂ (Alg n) :=
  (-I) • ∑ j : Fin n,insertAt (Fin.natAdd n j) * insertAt (j.castAdd n)

theorem L_eq (n : ℕ) : L n =
    I • ∑ j : Fin n,create (j.castAdd n) * create (Fin.natAdd n j) := by
  apply LinearMap.ext
  intro v
  simp only [L,wedgeOp_apply,omega_rows,omegaRow,oneRow,Finset.sum_mul,
    LinearMap.smul_apply,LinearMap.sum_apply,mul_apply_eq_comp,create_apply,
    covector_hol,covector_anti,Finset.smul_sum,smul_mul_assoc,mul_assoc]
  rfl

theorem gram_sum {ι : Type} (s : Finset ι) (u : ι → Alg n) (v : Alg n) :
    gram (∑ i ∈ s,u i) v = ∑ i ∈ s,gram (u i) v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,gram_add,ih,Finset.sum_insert hi]

theorem gram_sum' {ι : Type} (s : Finset ι) (u : ι → Alg n) (v : Alg n) :
    gram v (∑ i ∈ s,u i) = ∑ i ∈ s,gram v (u i) := by
  rw [gram_symm,gram_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (gram_symm _ _).symm

theorem Adjoint.sum {ι : Type} (s : Finset ι) {P Q : ι → Module.End ℂ (Alg n)}
    (h : ∀ i,Adjoint (P i) (Q i)) : Adjoint (∑ i ∈ s,P i) (∑ i ∈ s,Q i) := by
  intro v w
  simp only [LinearMap.sum_apply,gram_sum,gram_sum']
  exact Finset.sum_congr rfl fun i _ ↦ h i v w

theorem lef_adjoint (n : ℕ) : Adjoint (L n) (Λ n) := by
  rw [L_eq,Λ,← conj_I]
  exact Adjoint.smul _ (Adjoint.sum _ fun i ↦
    (adjoint_create (i.castAdd n)).mul (adjoint_create (Fin.natAdd n i)))

end ANNS.ChapterIII.Bidegree.FiberHodge
