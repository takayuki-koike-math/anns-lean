module

public import ANNS.ChapterI.EllipticGramSmooth
public import ANNS.ChapterI.EllipticBesselRepresentation

/-! # An explicit local bound on Hermitian integrals on compact sets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.EllipticLocal
open SmoothFields SmoothPartials CoordinatePDE WeakJets CompactSobolev L2Translations

open scoped ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n} {U K : Set (Chart n)}


theorem gramPair_bound (D : Block r) (u : Fiber r) {c : ℝ} (hc : ‖D‖ ≤ c) :
    ‖gramPair D u u‖ ≤ (r:ℝ)^2 * c * ∑ i,‖u i‖^2 := by
  have h0 := le_trans (norm_nonneg _) hc
  have hv (a : Fin r) : ‖u a‖^2 ≤ ∑ i, ‖u i‖^2 :=
    Finset.single_le_sum (f := fun i ↦ ‖u i‖^2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have h1 (a b : Fin r) : ‖u b‖ * ‖u a‖ ≤ ∑ i,‖u i‖^2 := by
    nlinarith [hv a,hv b,sq_nonneg (‖u b‖-‖u a‖)]
  simp only [gramPair,packMatrix_apply,map_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a : Fin r,∑ _b : Fin r, c * ∑ i,‖u i‖^2 := by
      apply Finset.sum_le_sum
      intro a _
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
      intro b _
      rw [norm_mul,Complex.norm_conj,norm_mul,mul_assoc]
      exact mul_le_mul ((norm_le_pi_norm (D a) b).trans ((norm_le_pi_norm D a).trans hc))
        (h1 a b) (by positivity) h0
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem L2_integral_sq (u : L2Chart n) {v : Chart n → ℂ} (h : u =ᵐ[volume] v) :
    (∫ y,‖v y‖^2) = ‖u‖^2 := by
  rw [@norm_sq_eq_re_inner ℂ,L2.inner_def,← integral_re (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [h] with y hy
  rw [hy,norm_sq_eq_re_inner (𝕜 := ℂ)]

theorem gram_integral_upper (D : Chart n → Block r) (u : Fin r → L2Chart n)
    {v : Chart n → Fiber r} (he : ∀ i,u i =ᵐ[volume] fun y ↦ v y i)
    {c : ℝ} (hc : ∀ y ∈ K,‖D y‖ ≤ c) (hz : ∀ y ∉ K,v y = 0) :
    (∫ y,gramPair (D y) (v y) (v y)).re ≤ (r:ℝ)^2*c * ∑ i,‖u i‖^2 := by
  have hi (a) : Integrable (fun y ↦ ‖v y a‖^2) volume :=
    ((Lp.memLp (u a)).ae_eq (he a)).integrable_norm_pow (by norm_num)
  apply (Complex.re_le_norm _).trans
  have hi' := integrable_finsetSum Finset.univ (fun a _ ↦ hi a)
  have he' : (∫ y,∑ i, ‖v y i‖^2) = ∑ i,‖u i‖^2 := by
    rw [integral_finsetSum _ (fun a _ ↦ hi a)]
    exact Finset.sum_congr rfl fun i _ ↦ L2_integral_sq (u i) (he i)
  rw [← he',← integral_const_mul]
  apply norm_integral_le_of_norm_le (hi'.const_mul _)
  filter_upwards with y
  by_cases hy : y ∈ K
  · exact gramPair_bound _ _ (hc y hy)
  simp [hz y hy,gramPair_zero]

end ANNS.EllipticLocal
