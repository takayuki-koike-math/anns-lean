module

public import ANNS.ChapterIII.TangentFrame
public import ANNS.ChapterIII.UnitaryNormalForm

/-! # ANNS III.1.12–14. The spectrum on a complex tangent plane is independent of the frame -/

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

variable {U V : Rect n m}

theorem Frame.rotate (h : Frame T U) (P : unitaryGroup (Fin m) ℂ) :
    Frame T (U * P.val) where
  unit := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ Uᴴ U,h.unit,Matrix.mul_one]
    exact P.property.1
  mem i := by rw [← mulVec_single_one,← mulVec_mulVec]; exact h.image _
  dim := h.dim

theorem gram_pull (hr : ContDiffAt ℝ 2 ρ x) (U : Rect n m) :
    gram ρ x U.col = pull (hessian (lift ρ) x) U := by
  ext i j
  change form ρ x _ _ = _
  rw [form,levi_matrix (smooth_lift hr),← h_e (pull (hessian (lift ρ) x) U) i j,h_pull]
  simp only [e,mulVec_single_one]

theorem gram_rotate (hr : ContDiffAt ℝ 2 ρ x) (U : Rect n m) (P : Mat m) :
    gram ρ x (U * P).col = pull (gram ρ x U.col) P := by
  rw [gram_pull hr,gram_pull hr]
  simp only [pull,conjTranspose_mul,transpose_transpose,Matrix.mul_assoc]

theorem charpoly_pull (A : Mat m) (P : unitaryGroup (Fin m) ℂ) :
    (pull A P.val).charpoly = A.charpoly := by
  have hp : P.val * P.valᴴ = 1 := P.property.2
  rw [pull,Matrix.charpoly_transpose,Matrix.charpoly_mul_comm,← Matrix.mul_assoc,hp,
    Matrix.one_mul,Matrix.charpoly_transpose]

theorem charpoly_frame (hr : ContDiffAt ℝ 2 ρ x) (hu : Frame T U) (hv : Frame T V) :
    (gram ρ x V.col).charpoly = (gram ρ x U.col).charpoly := by
  obtain ⟨P,rfl⟩ := hu.transition hv
  rw [gram_rotate hr,charpoly_pull]

theorem inertia_frame (hr : ContDiffAt ℝ 2 ρ x) (hu : Frame T U) (hv : Frame T V) :
    inertia (gram ρ x V.col) = inertia (gram ρ x U.col) := by
  unfold inertia values
  rw [charpoly_frame hr hu hv]

theorem oriented_inertia (hr : Defines M 2 ρ x) (hs : Defines M 2 σ x)
    (hside : ∀ᶠ z in 𝓝 x, ρ z < 0 ↔ σ z < 0)
    (hu : Frame (tangent ρ x) U) (hv : Frame (tangent σ x) V) :
    inertia (gram σ x V.col) = inertia (gram ρ x U.col) := by
  obtain ⟨_,_,hx,_,_,_,ht⟩ := mini_exercise_1_12_iv hr hs hside
  obtain ⟨he,h⟩ := ht x ⟨hx,hr.mem⟩
  rw [he] at hv
  rw [h m V.col hv.mem,inertia_frame (Filter.Eventually.self_of_nhds hr.regularity) hu hv]

theorem values_diagonal (r : Fin m → ℝ) :
    values (diagonal (fun i ↦ (r i:ℂ))) = Multiset.map r Finset.univ.val := by
  rw [values,Matrix.charpoly_diagonal,Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,Multiset.map_map]
    rfl
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

/-- Prescribed multiplicities in every orthonormal frame of the tangent space. -/
def IsEigenlist (ρ : H n → ℝ) (x : H n) (r : Fin m → ℝ) : Prop :=
  Module.finrank ℂ (tangent ρ x) = m ∧
    ∀ U : Rect n m, Frame (tangent ρ x) U →
      values (gram ρ x U.col) = Multiset.map r Finset.univ.val

theorem diagonal_frame (hr : ContDiffAt ℝ 2 ρ x) (hd : Module.finrank ℂ (tangent ρ x) = m) :
    ∃ (U : Rect n m) (r : Fin m → ℝ), Frame (tangent ρ x) U ∧ IsEigenlist ρ x r ∧
      gram ρ x U.col = diagonal (fun i ↦ (r i : ℂ)) := by
  obtain ⟨B,hb⟩ := frame_exists hd
  obtain ⟨P,r,he,_⟩ := lemma_1_8 (gram_hermitian hr B.col)
  have h := hb.rotate P
  have e := (gram_rotate hr B P.val).trans he
  refine ⟨_,r,h,⟨hd,fun V hv ↦ ?_⟩,e⟩
  unfold values
  rw [charpoly_frame hr h hv,e]
  exact values_diagonal r

end ANNS.ChapterIII.Hypersurface
