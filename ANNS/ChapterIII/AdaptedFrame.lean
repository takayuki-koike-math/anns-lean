module

public import ANNS.ChapterIII.UnitNormal

/-! # ANNS III.1.14. Completion by the last orthonormal column -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Hypersurface

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Levi Defining

variable {m : ℕ} {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))} {r : Fin m → ℝ}

def appendNormal (U : Rect (m+1) m) (v : H (m+1)) : Mat (m+1) :=
  Matrix.of fun i j ↦ Fin.lastCases (motive := fun _ ↦ ℂ) (v i) (U i) j

theorem append_cast (U : Rect (m+1) m) (v : H (m+1)) (j : Fin m) :
    (appendNormal U v).col j.castSucc = U.col j := by
  ext i
  simp [appendNormal]

theorem append_last (U : Rect (m+1) m) (v : H (m+1)) :
    (appendNormal U v).col (Fin.last m) = v := by
  ext i
  simp [appendNormal]

theorem append_unitary {U : Rect (m+1) m} {v : H (m+1)} {T : Submodule ℂ (H (m+1))}
    (hu : Frame T U) (hv : UnitNormal T v) : appendNormal U v ∈ unitaryGroup (Fin (m+1)) ℂ := by
  apply mem_unitaryGroup_iff'.mpr
  ext i j
  change star ((appendNormal U v).col i) ⬝ᵥ (appendNormal U v).col j = _
  rw [Matrix.one_apply]
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [append_last,ite_eq_left rfl,hv.1]
  · rw [append_last,append_cast,ite_eq_right (Fin.castSucc_ne_last _).symm,Matrix.star_dotProduct,
      hv.2 _ (hu.mem _),star_zero]
  · rw [append_last,append_cast,ite_eq_right (Fin.castSucc_ne_last _),hv.2 _ (hu.mem _)]
  · rename_i i j
    simp only [append_cast,Fin.castSucc_inj]
    change (Uᴴ * U) i j = _
    rw [hu.unit,Matrix.one_apply]

structure Adapted (ρ : H (m+1) → ℝ) (x : H (m+1)) (r : Fin m → ℝ) where
  U : unitaryGroup (Fin (m+1)) ℂ
  τ : ℝ
  pos : 0 < τ
  plane : Frame (tangent ρ x) (U.val.submatrix id Fin.castSucc)
  diag : gram ρ x (U.val.submatrix id Fin.castSucc).col = diagonal (fun i ↦ (r i:ℂ))
  normal : (τ:ℂ) * del ρ x (U.val.col (Fin.last m)) = I/2

theorem adapted_exists (hr : ContDiffAt ℝ 2 ρ x) (he : IsEigenlist ρ x r) :
    Nonempty (Adapted ρ x r) := by
  obtain ⟨U,hu,hd⟩ := prescribed_frame hr he
  obtain ⟨v,τ,hp,hv,hn⟩ := unit_normal (ρ := ρ) (x := x) (by rw [he.1])
  have eq : (appendNormal U v).submatrix id Fin.castSucc = U := by
    ext i j
    exact congrFun (append_cast U v j) i
  refine ⟨⟨⟨_,append_unitary hu hv⟩,τ,hp,?_,?_,?_⟩⟩ <;> simp only [eq,append_last,hu,hd,hn]

theorem eigenlist_exists (hr : Defines M 2 ρ x) : ∃ r : Fin m → ℝ, IsEigenlist ρ x r := by
  have hf : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  have hd := tangent_dim (hf.differentiableAt (by norm_num)) hr.regular
  obtain ⟨_,r,_,he,_⟩ := diagonal_frame hf (show Module.finrank ℂ (tangent ρ x) = m by omega)
  exact ⟨r,he⟩

end ANNS.ChapterIII.Hypersurface
