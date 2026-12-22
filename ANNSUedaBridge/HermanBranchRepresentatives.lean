module

public import ANNSUedaBridge.HermanBranchShift

/-! # ANNS III.3.11. The only possible changes of representative are zero and one period in either direction. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def periodExp (A : ℝ) (z : ℂ) := CircleKAM.turn (z/A)

theorem periodExp_eq (p : 0 < A) (e : periodExp A z = periodExp A w) :
    ∃ n : ℤ, z = w + n*(A:ℂ) := by
  have h := ofReal_ne_zero.mpr p.ne'
  obtain ⟨n,t⟩ := turn_equal e
  exact ⟨n,by rw [div_eq_iff h,add_mul,div_mul_cancel₀ _ h] at t;exact t⟩

theorem branch_choices (p : 1 < A) (i : z ∈ branchRegion A d)
    (j : w ∈ branchRegion A d) (e : periodExp A z = periodExp A w) :
    z = w ∨ z = w+A ∨ w = z+A := by
  obtain ⟨n,h⟩ := periodExp_eq (zero_lt_one.trans p) e
  obtain ⟨a,b⟩ := branch_width p i
  obtain ⟨k,l⟩ := branch_width p j
  have t := congrArg re h
  simp only [add_re,mul_re,intCast_re,ofReal_re,intCast_im,zero_mul,sub_zero] at t
  have v : (n:ℝ) < 2 := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ A)
    linarith
  have u : (-2:ℝ) < n := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ A)
    linarith
  have c : n < 2 := by exact_mod_cast v
  have f : -2 < n := by exact_mod_cast u
  interval_cases n
  · right;right;rw [h];push_cast;ring
  · left;simpa using h
  right;left;simpa using h
end Herman
end
end ANNS.ChapterIII.Dynamics
