module

public import ANNSUedaBridge.FormalIVEquations

/-! # ANNS IV.2.14. Descent of membership in a finitely generated ideal along a flat family -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {A B : Type*} [CommRing A] [CommRing B] {m : ℕ}

/-- The ideal of multipliers that bring t into the given span. -/
def denominators (a : Fin m → A) (t : A) : Ideal A :=
  Submodule.comap (LinearMap.mulRight A t) (Ideal.span (range a))

theorem mem_denominators (a : Fin m → A) (t u : A) :
    u ∈ denominators a t ↔ u * t ∈ Ideal.span (range a) := Iff.rfl

theorem flat_denominators (a : Fin m → A) (t : A) {f : A →+* B}
    (h : f.Flat) (e : f t ∈ Ideal.span (range (f ∘ a))) :
    (denominators a t).map f = ⊤ := by
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp e
  let b : Fin (m+1) → A := Fin.cons (-t) a
  let z : Fin (m+1) → B := Fin.cons 1 c
  have hz : row (f ∘ b) z = 0 := by
    rw [row_apply,Fin.sum_univ_succ]
    simp only [Function.comp_apply,b,z,Fin.cons_zero,Fin.cons_succ,map_neg,mul_one]
    rw [neg_add_eq_zero]
    exact (Eq.trans (Finset.sum_congr rfl fun i _ => mul_comm (f (a i)) (c i)) hc).symm
  obtain ⟨n,v,y,hv,hy⟩ := flat_generates h hz
  have d (j : Fin n) : v j 0 ∈ denominators a t := by
    rw [mem_denominators,mul_comm]
    have u := hv j
    rw [row_apply,Fin.sum_univ_succ] at u
    simp only [b,Fin.cons_zero,Fin.cons_succ,neg_mul,neg_add_eq_zero] at u
    rw [u]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span (mem_range_self i))
  have hn : (1 : B) ∈ (denominators a t).map f := by
    have l : (1 : B) = ∑ j, y j * f (v j 0) := by
      have p := congrFun hy 0
      simpa only [z,Fin.cons_zero,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply] using p
    rw [l]
    exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (d j))
  refine top_unique fun u _ => ?_
  simpa only [mul_one] using Ideal.mul_mem_left _ u hn

theorem member_of_denominators {a : Fin m → A} {t : A} (e : denominators a t = ⊤) :
    t ∈ Ideal.span (range a) := by
  simpa only [one_mul] using (mem_denominators a t 1).mp (by rw [e]; exact Submodule.mem_top)

end ANNS.ChapterIV.SteinLimit
