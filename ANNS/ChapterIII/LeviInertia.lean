module

public import ANNS.ChapterIII.LeviSpectrum

/-! # ANNS III.1.12(iv) and III.1.13. Oriented and unoriented invariants -/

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

variable {m : ℕ}

/-- Test in a common frame. All the comparison results hold also for
a nonorthogonal or redundant list of tangent vectors. -/
def gram (ρ : H n → ℝ) (x : H n) (v : Fin m → H n) : Mat m :=
  Matrix.of fun i j ↦ form ρ x (v i) (v j)

def FlatAt (ρ : H n → ℝ) (x : H n) : Prop :=
  ∀ u ∈ tangent ρ x, ∀ v ∈ tangent ρ x, form ρ x u v = 0

theorem gram_hermitian (hr : ContDiffAt ℝ 2 ρ x) (v : Fin m → H n) :
    (gram ρ x v).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact (levi_real (smooth_lift hr) (Eventually.of_forall (lift_real ρ)) (v i) (v j)).symm

theorem gram_scale {c : ℝ}
    (h : ∀ u ∈ tangent ρ x, ∀ v ∈ tangent ρ x, form σ x u v = (c:ℂ) * form ρ x u v)
    {v : Fin m → H n} (hv : ∀ i, v i ∈ tangent ρ x) :
    gram σ x v = (c:ℂ) • gram ρ x v := by
  ext i j
  exact h _ (hv i) _ (hv j)

theorem mini_exercise_1_12_iv (hr : Defines M 2 ρ x) (hs : Defines M 2 σ x)
    (hside : ∀ᶠ z in 𝓝 x, ρ z < 0 ↔ σ z < 0) :
    ∃ (V : Set (H n)) (a : H n → ℝ), x ∈ V ∧ IsOpen V ∧ ContDiffOn ℝ 1 a V ∧
      (∀ y ∈ V, 0 < a y ∧ σ y = a y * ρ y) ∧
      ∀ y ∈ V ∩ M, tangent σ y = tangent ρ y ∧
        ∀ (k : ℕ) (v : Fin k → H n), (∀ i, v i ∈ tangent ρ y) →
          inertia (gram σ y v) = inertia (gram ρ y v) := by
  obtain ⟨V,a,hx,ho,hv,ha,he,hp,ht⟩ := compare_near hr hs (hr.near (by norm_num))
  refine ⟨V,a,hx,ho,ha,fun y hy ↦ ⟨hp hside y hy,(he y hy).2⟩,?_⟩
  intro y hy
  obtain ⟨_,_,h,h'⟩ := ht y hy
  have hd : ContDiffAt ℝ 2 ρ y := Filter.Eventually.self_of_nhds ((hv hy.1) hy.2).regularity
  refine ⟨h, fun k v hw ↦ ?_⟩
  rw [gram_scale h' hw]
  exact inertia_pos (gram_hermitian hd v) (hp hside y hy.1)

theorem remark_1_13 (hr : Defines M 2 ρ x) (hs : Defines M 2 σ x) :
    (FlatAt σ x ↔ FlatAt ρ x) ∧ ∀ (k : ℕ) (v : Fin k → H n),
      (∀ i, v i ∈ tangent ρ x) → (gram σ x v).rank = (gram ρ x v).rank := by
  obtain ⟨V,a,hx,_,_,_,he,_,ht⟩ := compare_near hr hs univ_mem
  obtain ⟨_,_,h,h'⟩ := ht x ⟨hx,hr.mem⟩
  have hu := (he x hx).1
  constructor
  · unfold FlatAt
    rw [h]
    have hu' : (a x:ℂ) ≠ 0 := by exact_mod_cast hu
    apply forall_congr'
    intro u
    apply forall_congr'
    intro hu
    apply forall_congr'
    intro v
    apply forall_congr'
    intro hv
    rw [h' _ hu _ hv,mul_eq_zero,or_iff_right hu']
  · intro k v hv
    rw [gram_scale h' hv,rank_scale _ hu]

theorem remark_1_13_reverse (hr : Defines M 2 ρ x)
    {v : Fin m → H n} (hv : ∀ i, v i ∈ tangent ρ x) :
    tangent (-ρ) x = tangent ρ x ∧
      inertia (gram (-ρ) x v) = ((inertia (gram ρ x v)).2.1,(inertia (gram ρ x v)).1,
        (inertia (gram ρ x v)).2.2) := by
  have hd : ContDiffAt ℝ 2 ρ x := Filter.Eventually.self_of_nhds hr.regularity
  have he : ∀ᶠ y in 𝓝 x, (-ρ) y = (fun _ ↦ (-1:ℝ)) y * ρ y := by simp
  have h := hd.differentiableAt (by norm_num)
  refine ⟨(mini_exercise_1_12_ii h h.neg hr.zero (differentiableAt_const (-1:ℝ))
    (by norm_num) he).2.2,?_⟩
  rw [gram_scale (fun _ hu _ hw ↦ mini_exercise_1_12_iii hd hr.zero contDiffAt_const he hu hw) hv]
  exact inertia_neg (gram_hermitian hd v) (by norm_num)

end ANNS.ChapterIII.Hypersurface
