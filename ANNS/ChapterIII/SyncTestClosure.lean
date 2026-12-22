module

public import ANNS.ChapterIII.SyncTestSpan

/-! # ANNS III.2.71–72. Separation modulo the test ideal and the determinant criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1260000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization

open Samuel Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D I : Ideal A}
    {a x y : A} {ι σ τ : Type} {m n k d r C₀ : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {H : ℕ → ℕ}
variable {p : σ → Multiset ι} {z : σ → A}

theorem closed_ideal [IsLocalRing A] [IsNoetherianRing A]
    (b : ∀ n : ℕ, a ∈ D ⊔ maximalIdeal A ^ n) : a ∈ D := by
  by_cases h : D = ⊤
  · rw [h]; trivial
  let _ : Nontrivial (A ⧸ D) := Ideal.Quotient.nontrivial_iff.mpr h
  let f := Ideal.Quotient.mk D
  let _ : IsLocalHom f := by
    constructor
    intro x u
    obtain ⟨b,hb⟩ := u.exists_right_inv
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
    have p : 1 - x*y ∈ D := Ideal.Quotient.eq.mp (by rw [map_one,map_mul]; exact hb.symm)
    by_contra v
    have r := (maximalIdeal A).add_mem (le_maximalIdeal h p)
      (Ideal.mul_mem_right y (maximalIdeal A) (show x ∈ maximalIdeal A from v))
    rw [sub_add_cancel] at r
    exact (Ideal.ne_top_iff_one _).mp (maximalIdeal.isMaximal A).ne_top r
  let _ : IsLocalRing (A ⧸ D) := IsLocalRing.of_surjective f Ideal.Quotient.mk_surjective
  have t : Ideal.map f (maximalIdeal A) ≤ maximalIdeal (A ⧸ D) :=
    ((local_hom_tfae f).out 1 3).mp (by infer_instance)
  have z : f a ∈ ⨅ n : ℕ, maximalIdeal (A ⧸ D) ^ n := by
    apply Ideal.mem_iInf.mpr
    intro n
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp (b n)
    rw [map_add,show f x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx,zero_add]
    apply Ideal.pow_right_mono t n
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f hy
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_bot] at z
  exact Ideal.Quotient.eq_zero_iff_mem.mp z

theorem short_det [Fintype σ] [DecidableEq σ] [Fintype τ]
    (X : σ → τ → B) (c : σ → τ → B) (h : Fintype.card τ < Fintype.card σ) :
    (Matrix.of fun i j => ∑ l, c j l * X i l).det = 0 := by
  rw [sum_columns (fun j l i => c j l * X i l)]
  refine Finset.sum_eq_zero fun q _ => ?_
  refine (Matrix.det_mul_row (fun j => c j (q j)) (Matrix.of fun i j => X i (q j))).trans ?_
  have e : ¬ Function.Injective q := fun a =>
    (not_le_of_gt h) (Fintype.card_le_of_injective q a)
  obtain ⟨i,j,v,t⟩ := Function.not_injective_iff.mp e
  rw [Matrix.det_zero_of_column_eq t (by intro u; simp [v]),mul_zero]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Synchronization
