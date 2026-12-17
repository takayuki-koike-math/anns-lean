module

public import ANNS.ChapterIII.MonomialAverage

/-! # ANNS III.1.23. An elementary coefficient bound on a coordinate torus -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 360000

namespace ANNS.ChapterIII.PowerSeries

open Filter Set Metric
open scoped Topology NNReal Classical

open Hardy
variable {ι : Type} [Fintype ι]

def sameRadii (x y : W ι) := ∀ i, ‖y i‖ = ‖x i‖

theorem rotate_radii {x y : W ι} (hy : sameRadii x y) (j : ι) {t : ℂ} (ht : ‖t‖ = 1) :
    sameRadii x (diagonal (fun i ↦ if i = j then t else 1)
      (by intro i;split <;> simp [ht]) y) := by
  intro i
  change ‖(if i = j then t else 1) * y i‖ = _
  rw [norm_mul,hy i]
  split <;> simp [ht]

theorem average_bound {x : W ι} {T : Finset (ι → ℕ)} {c : (ι → ℕ) → ℂ} {C : ℝ}
    (h : ∀ y, sameRadii x y → ‖polynomialSum c T y‖ ≤ C) (j : ι) {t : ℂ}
    (ht : ‖t‖ = 1) (a : ι → ℕ) (y : W ι) (hy : sameRadii x y) :
    ‖polynomialSum (averageCoeff j t a c) T y‖ ≤ C := by
  rw [average_sum j ht,norm_div,show ‖(2:ℂ)‖ = 2 by norm_num,div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_inv,norm_pow,ht,one_pow,inv_one,one_mul,mul_two]
  exact add_le_add (h y hy) (h _ (rotate_radii hy j ht))

/-- Apply a two-point averaging operator for each unwanted exponent.
The chosen exponent stays fixed and the uniform bound does not increase. -/
theorem isolate_bound {x : W ι} {T : Finset (ι → ℕ)} {c : (ι → ℕ) → ℂ} {C : ℝ}
    (h : ∀ y, sameRadii x y → ‖polynomialSum c T y‖ ≤ C) {a : ι → ℕ} (ha : a ∈ T) :
    ‖c a * mono a x‖ ≤ C := by
  induction T using Finset.strongInductionOn generalizing c with
  | _ T ih =>
    by_cases hp : ∀ b ∈ T, b = a
    · have hh : T = {a} := Finset.eq_singleton_iff_unique_mem.mpr ⟨ha,hp⟩
      simpa only [hh,polynomialSum,Finset.sum_singleton] using h x (fun _ ↦ rfl)
    push Not at hp
    obtain ⟨b,hb,hne⟩ := hp
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hne.symm
    obtain ⟨t,ht,he⟩ := opposite_phase hj
    let d := averageCoeff j t a c
    have hd : d b = 0 := averageCoeff_kill j ht he c
    have hh (y : W ι) (hy : sameRadii x y) : ‖polynomialSum d (T.erase b) y‖ ≤ C := by
      have hz : polynomialSum d (T.erase b) y = polynomialSum d T y := by
        simpa only [polynomialSum,hd,zero_mul,add_zero] using
          (Finset.sum_erase_add T (fun l ↦ d l * mono l y) hb)
      rw [hz]
      exact average_bound h j ht a y hy
    have hi := ih _ (Finset.erase_ssubset hb) hh (Finset.mem_erase.mpr ⟨hne.symm,ha⟩)
    rwa [show d a = c a from averageCoeff_self j ht a c] at hi

end ANNS.ChapterIII.PowerSeries
