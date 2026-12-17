module

public import ANNS.ChapterIII.TotalFormDegree

/-! # ANNS III.2.19. Degree of d, of the extension D and of its curvature matrix. -/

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

theorem OneForm.total {a : Local U} (ha : OneForm a) :
    a ∈ totalDegree U 1 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := ha
  exact Submodule.add_mem _ (total_mem hu rfl) (total_mem hv rfl)

theorem total_d {v : Local U} (hv : v ∈ totalDegree U k) :
    d (direction U) v ∈ totalDegree U (k+1) := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,e,h⟩ := h
    exact Submodule.add_mem _ (total_mem (hol_shift _ h) (by omega))
      (total_mem (anti_shift _ h) (by omega))
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

theorem total_operate {Γ : Square U r} (hΓ : IsOne Γ) {v : Column U r}
    (hv : ∀ i, v i ∈ totalDegree U k) (i : Fin r) :
    operate Γ v i ∈ totalDegree U (k+1) := by
  refine Submodule.add_mem _ (total_d (hv i)) ?_
  change (∑ j, Γ i j * v j) ∈ _
  rw [Nat.add_comm k 1]
  exact Submodule.sum_mem _ fun j _ ↦ total_wedge (hΓ i j).total (hv j)

theorem total_curvature {Γ : Square U r} (hΓ : IsOne Γ) (i j : Fin r) :
    curvature Γ i j ∈ totalDegree U 2 := by
  rw [curvature_apply]
  exact Submodule.add_mem _ (total_d (hΓ i j).total)
      (Submodule.sum_mem _ fun k _ ↦ total_wedge (hΓ i k).total (hΓ k j).total)

end Connection

end ANNS.ChapterIII.Bidegree.WithFrame
