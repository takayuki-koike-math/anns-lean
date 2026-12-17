module

public import ANNS.ChapterIII.FrameSpectrum

/-! # ANNS III.1.14. A diagonal tangent frame for any prescribed eigenvalue ordering -/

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

variable {n : ℕ} {ρ σ a : H n → ℝ} {M : Set (H n)} {x : H n}

variable {m : ℕ} {T : Submodule ℂ (H n)}

open Polynomial in
theorem charpoly_of_values {A B : Mat m} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hv : values A = values B) : A.charpoly = B.charpoly := by
  rw [values_hermitian hA,values_hermitian hB] at hv
  rw [hA.charpoly_eq,hB.charpoly_eq,Finset.prod_eq_multiset_prod,Finset.prod_eq_multiset_prod]
  have e := congrArg (Multiset.map fun t : ℝ ↦ X - C (t:ℂ)) hv
  rw [Multiset.map_map,Multiset.map_map] at e
  exact congrArg Multiset.prod e

open Unitary in
theorem rotate_of_values {A B : Mat m} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hv : values A = values B) :
    ∃ P : unitaryGroup (Fin m) ℂ, pull A P.val = B := by
  have he := (hA.transpose.eigenvalues_eq_eigenvalues_iff hB.transpose).mpr
    (by rw [charpoly_transpose,charpoly_transpose]; exact charpoly_of_values hA hB hv)
  let U := hA.transpose.eigenvectorUnitary
  let V := hB.transpose.eigenvectorUnitary
  have e : pull A U.val = pull B V.val := by
    have d := hA.transpose.conjStarAlgAut_star_eigenvectorUnitary
    rw [he,← hB.transpose.conjStarAlgAut_star_eigenvectorUnitary,conjStarAlgAut_star_apply,
      conjStarAlgAut_star_apply] at d
    exact congrArg Matrix.transpose d
  refine ⟨U * star V,?_⟩
  change pull A (U.val * V.valᴴ) = B
  rw [pull_mul,e,← pull_mul,show V.val * V.valᴴ = 1 from V.property.2]
  simp [pull]

theorem prescribed_frame (hr : ContDiffAt ℝ 2 ρ x) {r : Fin m → ℝ}
    (he : IsEigenlist ρ x r) : ∃ U : Rect n m, Frame (tangent ρ x) U ∧
      gram ρ x U.col = diagonal (fun i ↦ (r i : ℂ)) := by
  obtain ⟨B,hb⟩ := frame_exists he.1
  have h := (he.2 B hb).trans (values_diagonal r).symm
  obtain ⟨P,hp⟩ := rotate_of_values (gram_hermitian hr B.col)
    (isHermitian_diagonal_iff.mpr fun i ↦ show star (r i:ℂ) = _ from conj_ofReal _) h
  exact ⟨_,hb.rotate P,(gram_rotate hr B P.val).trans hp⟩

end ANNS.ChapterIII.Hypersurface
