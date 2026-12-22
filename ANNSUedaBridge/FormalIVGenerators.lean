module

public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Maps

/-! # ANNS IV.2.14. Finite lifts and nilpotent layers -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {R S : Type*} [CommRing R] [CommRing S]

theorem lift_inclusion {f : R →+* S} (hf : Surjective f)
    {I J : Ideal R} (h : I.map f ≤ J.map f) : I ≤ J ⊔ RingHom.ker f := by
  have g := Ideal.map_le_iff_le_comap.mp h
  rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot] at g
  exact g

theorem finite_lift {f : R →+* S} (hf : Surjective f) (I : Ideal R) (fg : (I.map f).FG) :
    ∃ N : Ideal R, N.FG ∧ N ≤ I ∧ I ≤ N ⊔ RingHom.ker f := by
  obtain ⟨r,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp fg
  have h (i : Fin r) : ∃ x : R, x ∈ I ∧ f x = v i := by
    refine Ideal.mem_image_of_mem_map_of_surjective f hf ?_
    rw [← hv]
    exact Submodule.subset_span (show v i ∈ range v from ⟨i,rfl⟩)
  choose w hw ew using h
  let N : Ideal R := Ideal.span (range w)
  have sub : N ≤ I := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact hw i
  refine ⟨N,Submodule.fg_span (finite_range w),sub,lift_inclusion hf ?_⟩
  have e : (f ∘ w) = v := funext ew
  rw [show N = Ideal.span (range w) from rfl,Ideal.map_span,← range_comp,e]
  exact hv.symm.le

/-- Nakayama with a nilpotent ideal does not require finite generation. -/
theorem nil_generate {I N : Ideal R} (h : I ≤ N ⊔ I ^ 2) {n : ℕ} (nil : I ^ (n+1) = ⊥) :
    I ≤ N := by
  have step (k : ℕ) : I ≤ N ⊔ I ^ (k+1) := by
    induction k with
    | zero => simpa only [Nat.zero_add, pow_one] using (le_sup_right : I ≤ N ⊔ I)
    | succ k ih =>
      have ht : I ^ 2 ≤ N ⊔ I ^ (k+1+1) := by
        rw [pow_two, pow_succ _ (k+1)]
        refine (Ideal.mul_mono ih le_rfl).trans ?_
        rw [Ideal.sup_mul]
        exact sup_le (Ideal.mul_le_left.trans le_sup_left) le_sup_right
      exact h.trans (sup_le le_sup_left ht)
  simpa only [nil,sup_bot_eq] using step n

end ANNS.ChapterIV.SteinLimit
