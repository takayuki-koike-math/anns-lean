module

public import ANNS.ChapterI.GreenePoissonRegularity

/-! # Real Dirichlet pairing, positivity and symmetry of the weighted expression
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.GreeneWu
open EllipticLocal CoordinatePDE

variable {n : ℕ} {U K : Set (Chart n)} {x : Chart n}
    {f g : Chart n → ℝ} {F G : Chart n → ℂ}

namespace Divergence
variable {P : Divergence n}

/-- The differential expression with respect to Lebesgue measure. -/
def weighted (P : Divergence n) (f : Chart n → ℝ) (x : Chart n) := P.ρ x * P.delta f x

theorem weighted_support (P : Divergence n) (f : Chart n → ℝ) :
    tsupport (P.weighted f) ⊆ tsupport f :=
  (tsupport_mul_subset_right (f := P.ρ) (g := P.delta f)).trans (P.delta_support f)

theorem Good.weighted (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (P.weighted f) U := h.density.mul (h.delta ho hf)

theorem Good.energy_symm (h : P.Good U) (hx : x ∈ U) (f g : Chart n → ℝ) :
    P.energy f g x = P.energy g f x := by
  unfold Divergence.energy
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [h.symmetric hx i j]; ring

theorem Good.energy_nonneg (h : P.Good U) (hx : x ∈ U) (f : Chart n → ℝ) :
    0 ≤ P.energy f f x := by
  have hh := (h.definite x hx).posSemidef.dotProduct_mulVec_nonneg (fun i ↦ rd i f x)
  simpa [Divergence.energy,dotProduct,Matrix.mulVec,Finset.mul_sum,mul_comm,
    mul_left_comm,mul_assoc] using hh

theorem rd_off (i : Fin n) (hx : x ∉ tsupport f) : rd i f x = 0 := by
  have he : f =ᶠ[𝓝 x] (fun _ ↦ 0) := notMem_tsupport_iff_eventuallyEq.mp hx
  rw [(rd_congr he i).eq_of_nhds]
  simp [rd]

theorem Good.real_green (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (hs : tsupport g ⊆ U) :
    (∫ y,P.weighted f y * g y) = ∫ y,P.ρ y * P.energy f g y := by
  let F := fun y ↦ (f y : ℂ)
  let G := fun y ↦ (g y : ℂ)
  have hF : ContDiffOn ℝ ∞ F U := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hG : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp hg
  have ht : tsupport G ⊆ tsupport g := comp_support Complex.ofRealCLM (map_zero _) _
  have he := h.green ho hF hG (hc.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs)
  have hi := h.pairTerm_int ho hF hG (hc.of_isClosed_subset (isClosed_tsupport _) ht) (ht.trans hs)
  have hh : EqOn (P.divergenceForm F) (fun y ↦ (P.weighted f y : ℂ)) U :=
    fun _ ↦ h.form_eq ho hf
  rw [density_local hh (ht.trans hs)] at he
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]
  change densityPair (fun y ↦ (P.weighted f y : ℂ)) G = _
  rw [he]
  conv_lhs =>
    enter [2,i]
    rw [← integral_finsetSum Finset.univ (fun j _ ↦ hi i j)]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ
    (fun j _ ↦ hi i j))]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ U
  · rw [h.energy_symm hy]
    have h1 (i) : diff [i] F y = (rd i f y : ℂ) := rd_ofReal ho hf i hy
    have h2 (i) : diff [i] G y = (rd i g y : ℂ) := rd_ofReal ho hg.contDiffOn i hy
    simp only [pairTerm,Divergence.cFlux,h1,h2,Divergence.coeff,Divergence.energy,
      Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · have hx : y ∉ tsupport g := fun e ↦ hy (hs e)
    have hz (i) : diff [i] G y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun e ↦ hx (ht (diff_support _ _ e)))
    simp [pairTerm,hz,Divergence.energy,fun i ↦ rd_off i hx]

end Divergence

end ANNS.GreeneWu
