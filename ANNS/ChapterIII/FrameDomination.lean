module

public import ANNS.ChapterIII.FrameGram

/-! # ANNS III.2.100. Trace domination for all complex components of an integration current -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000

namespace ANNS.ChapterIII.Bidegree.Frame

open Complex ExteriorAlgebra ComplexTangent Matrix Positivity OneOne
open ComplexGeometry.Atlas.Paired
open scoped ComplexConjugate Classical ComplexOrder Matrix

variable {n m d p q k : ℕ}

theorem bound_pair (L : H p →L[ℂ] H n) (U V : Index p n) :
    ‖realize (p*2) (pair (selector U).row (selector V).row) (fun i ↦ L (paired p i))‖ ≤
      (2:ℝ)^p * J L := by
  rw [complex_density,back,pull_pair,pair_det,map_smul,density_volume,smul_eq_mul,mul_one,
    norm_mul,norm_pow,Complex.norm_ofNat,norm_mul,norm_conj]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h (x y : ℝ) (hx : x^2 ≤ J L) (hy : y^2 ≤ J L) : x * y ≤ J L := by
    nlinarith [sq_nonneg (x-y)]
  exact h _ _ (minor_bound U L) (minor_bound V L)

theorem bound (p : ℕ) (w : Alg n) :
    ∃ C : ℝ,0 ≤ C ∧ ∀ L : H p →L[ℂ] H n,
    ‖realize (p*2) w (fun i ↦ L (paired p i))‖ ≤ C * J L := by
  refine exterior_induction (fun u ↦ ∃ C : ℝ,0 ≤ C ∧ ∀ L : H p →L[ℂ] H n,
    ‖realize (p*2) u (fun i ↦ L (paired p i))‖ ≤ C * J L) ?_ ?_ ?_ ?_ w
  · intro j k U V
    by_cases h : (p,p) = (j,k)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      refine ⟨2^p,by positivity,fun L ↦ ?_⟩
      simpa only [pair_selector,map_smul,ContinuousAlternatingMap.smul_apply,
        norm_smul,norm_pow,norm_I,one_pow,one_mul] using bound_pair L U V
    exact ⟨0,le_rfl,fun L ↦ by rw [other_degree L (basis_type U V) h,norm_zero,zero_mul]⟩
  · exact ⟨0,le_rfl,fun L ↦ by simp⟩
  · rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a+b,add_nonneg ha hb,fun L ↦ ?_⟩
    rw [map_add,ContinuousAlternatingMap.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hx L) (hy L))
  · rintro c x ⟨a,ha,hx⟩
    refine ⟨‖c‖*a,by positivity,fun L ↦ ?_⟩
    rw [map_smul,ContinuousAlternatingMap.smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hx L) (norm_nonneg _)

end ANNS.ChapterIII.Bidegree.Frame
