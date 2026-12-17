module

public import ANNS.ChapterIII.InertiaCongruence

/-! # ANNS III.1, p.374. Hermitian congruence with the first-variable-linear convention -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.Sylvester

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

open Hypersurface

variable {n m : ℕ} {r : Fin n → ℝ} {s : Fin m → ℝ} {A : Mat n} {B : Mat m}

theorem hermitian_pull (ha : A.IsHermitian) (P : Matrix (Fin n) (Fin m) ℂ) :
    (pull A P).IsHermitian :=
  (Matrix.isHermitian_conjTranspose_mul_mul P ha.transpose).transpose

variable {P : Mat n}

theorem invertible (hp : P.det ≠ 0) : IsUnit P :=
  P.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hp)

theorem inertia_pull (ha : A.IsHermitian) (hp : P.det ≠ 0) :
    inertia (pull A P) = inertia A := by
  have hi : Function.Injective P.toLin' := Matrix.mulVec_injective_of_isUnit (invertible hp)
  let L := LinearEquiv.ofBijective P.toLin' ⟨hi,(LinearMap.injective_iff_surjective.mp hi)⟩
  exact congruence (hermitian_pull ha P) ha L fun u ↦ (h_pull A P u u).symm

theorem rank_pull (A : Mat n) (hp : P.det ≠ 0) : (pull A P).rank = A.rank := by
  have hc : Pᴴ.det ≠ 0 := by rw [det_conjTranspose]; exact star_ne_zero.mpr hp
  rw [pull,rank_transpose,rank_mul_eq_left_of_det_ne_zero _ _ hp,
    rank_mul_eq_right_of_det_ne_zero _ _ hc,rank_transpose]

theorem posDef_pull (A : Mat n) (hp : P.det ≠ 0) :
    (pull A P).PosDef ↔ A.PosDef := by
  rw [pull,PosDef.transpose_iff,← star_eq_conjTranspose,
    Matrix.IsUnit.posDef_star_left_conjugate_iff (invertible hp),PosDef.transpose_iff]

theorem posSemidef_pull (A : Mat n) (hp : P.det ≠ 0) :
    (pull A P).PosSemidef ↔ A.PosSemidef := by
  rw [pull,posSemidef_transpose_iff,← star_eq_conjTranspose,
    Matrix.IsUnit.posSemidef_star_left_conjugate_iff (invertible hp),posSemidef_transpose_iff]

theorem zero_pull (A : Mat n) (hp : P.det ≠ 0) : pull A P = 0 ↔ A = 0 := by
  constructor
  · intro he
    have h := congrArg (fun M ↦ pull M P⁻¹) he
    rw [← pull_mul,mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hp)] at h
    simpa [pull] using h
  · rintro rfl
    simp [pull]

end ANNS.ChapterIII.Sylvester
