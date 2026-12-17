module

public import ANNS.ChapterIII.WedgeConjugation
public import ANNS.ChapterIII.RealBidegree

/-! # ANNS III.2.20. The conjugate-transpose of a form matrix and the two Dolbeault operators. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Bidegree.WithFrame

open Complex ComplexTangent TopologicalSpace Filter Set
open scoped ComplexConjugate Classical ContDiff Topology TensorProduct
open TensorProduct OneOne Jacobian Wirtinger Levi

variable {n m p q r s : ℕ} {U : Opens (H n)} {V : Opens (H m)} {x : H n} {F : H n → H m}

namespace Connection

open Matrix

variable {k l : ℕ}

theorem cbar_degree {u : Local U} (hu : u ∈ degree U p q) :
    cbar U u ∈ degree U q p := by
  induction hu using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨a,j,k,rfl⟩ := hv
    change barField _ (_ ⊗ₜ[ℂ] _) ∈ _
    rw [barField_basic,map_mul,bar_hol,bar_anti,word_comm .anti .hol,tmul_smul]
    exact Submodule.smul_mem _ _ (pure_mem _ _ _)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [cbar_smul]; exact Submodule.smul_mem _ _ ha

def adj (L : Table U r s) : Table U s r := Lᵀ.map (cbar U)

theorem adj_apply (L : Table U r s) (i : Fin s) (j : Fin r) :
    adj L i j = cbar U (L j i) := rfl

theorem adj_adj (L : Table U r s) : adj (adj L) = L :=
  Matrix.ext fun _ _ ↦ cbar_twice _

theorem adj_add (L M : Table U r s) : adj (L+M) = adj L + adj M :=
  Matrix.ext fun i j ↦ map_add (cbar U) (L j i) (M j i)

theorem adj_zero : adj (0 : Table U r s) = 0 := Matrix.ext fun _ _ ↦ map_zero (cbar U)

theorem adj_one : adj (1 : Square U r) = 1 := by
  ext i j
  simp [adj_apply,Matrix.one_apply,eq_comm]

theorem Typed.adjoint {L : Table U r s} (h : Typed p q L) : Typed q p (adj L) :=
  fun i j ↦ cbar_degree (h j i)

theorem adj_op (t : Side) (L : Table U r s) :
    adj (opMatrix t L) = opMatrix (swapSide t) (adj L) :=
  Matrix.ext fun _ _ ↦ cbar_partial _ _

theorem adj_diff (L : Table U r s) : adj (diff L) = diff (adj L) :=
  Matrix.ext fun _ _ ↦ cbar_d _

theorem adj_pull (h : Substitution F U V) (M : Square V r) :
    adj (pullM h r M) = pullM h r (adj M) :=
  Matrix.ext fun _ _ ↦ (pull_bar h _).symm

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
