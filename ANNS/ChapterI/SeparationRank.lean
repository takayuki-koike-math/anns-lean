module

public import ANNS.ChapterI.ExactFiniteDimensional
public import Mathlib.Analysis.Complex.Basic

/-! # I.8.56. Rank loss and the obstruction in degree one -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.Hypersurface

variable {P A B C D : Type*} [AddCommGroup P] [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] [Module ℂ P] [Module ℂ A] [Module ℂ B]
    [Module ℂ C] [Module ℂ D]

/-- Rank-nullity in the exact fragment starting with an injection.
In particular, nothing is assumed about the dimension of the unknown complement. -/
theorem separation_rank (i : P →ₗ[ℂ] A × B) (j : A × B →ₗ[ℂ] C) (k : C →ₗ[ℂ] D)
    (hi : Injective i) (hij : i.range=j.ker) (hjk : j.range=k.ker)
    [FiniteDimensional ℂ P] [FiniteDimensional ℂ B] [FiniteDimensional ℂ C]
    (he : Module.finrank ℂ P=Module.finrank ℂ B) :
    FiniteDimensional ℂ A ∧ Module.finrank ℂ A ≤ Module.finrank ℂ C ∧
      (Subsingleton D → Module.finrank ℂ A=Module.finrank ℂ C) := by
  let : FiniteDimensional ℂ (A × B) := ExactFiniteDimensional.of_exact i j hij
  let : FiniteDimensional ℂ A := Module.Finite.of_surjective (LinearMap.fst ℂ A B)
    (fun x ↦ ⟨(x,0),rfl⟩)
  have h := j.finrank_range_add_finrank_ker
  rw [← hij,LinearMap.finrank_range_of_inj hi,he,Module.finrank_prod] at h
  have hj := Nat.add_right_cancel h
  refine ⟨inferInstance,hj ▸ Submodule.finrank_le j.range,fun hd ↦ ?_⟩
  have hk : k.ker=⊤ := eq_top_iff.mpr fun x _ ↦ LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
  rw [← hj,hjk,hk,finrank_top]

end ANNS.Hypersurface
