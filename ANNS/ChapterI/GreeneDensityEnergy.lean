module

public import ANNS.ChapterI.GreeneDensityAction

/-! # Green identity on arbitrary open chart domains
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

def cFlux (P : Divergence n) (F : Chart n → ℂ) (i j : Fin n) (y : Chart n) :=
  (P.coeff i j y : ℂ) * diff [j] F y

def pairTerm (P : Divergence n) (F G : Chart n → ℂ) (i j : Fin n) (y : Chart n) :=
  P.cFlux F i j y * diff [i] G y

theorem Good.cFlux (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U) (i j : Fin n) :
    ContDiffOn ℝ ∞ (P.cFlux F i j) U :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (h.coeff i j)).mul (diff_smooth ho hf [j])

theorem Good.symmetric (h : P.Good U) (hx : x ∈ U) (i j : Fin n) :
    P.a x i j = P.a x j i := by
  simpa using (h.definite x hx).isHermitian.apply j i

theorem Good.flux_swap (h : P.Good U) (hx : x ∈ U) (i j : Fin n) :
    P.pairTerm F G i j x = P.pairTerm G F j i x := by
  unfold pairTerm Divergence.cFlux Divergence.coeff
  rw [h.symmetric hx i j]
  ring

theorem Good.pairTerm_int (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (hs : tsupport G ⊆ U) (i j : Fin n) :
    Integrable (P.pairTerm F G i j) volume :=
  density_integrable ho (h.cFlux ho hf i j) (diff_smooth_global [i] hg)
    (hc.of_isClosed_subset (isClosed_tsupport _) (diff_support _ G)) ((diff_support _ G).trans hs)

theorem Good.green (h : P.Good U) (ho : IsOpen U) (hf : ContDiffOn ℝ ∞ F U)
    (hg : ContDiff ℝ ∞ G) (hc : HasCompactSupport G) (hs : tsupport G ⊆ U) :
    densityPair (P.divergenceForm F) G = ∑ i,∑ j,∫ y,P.pairTerm F G i j y := by
  let a := fun i j y ↦ diff [i] (P.cFlux F i j) y * G y
  have hi (i j) : Integrable (a i j) volume :=
    density_integrable ho (diff_smooth ho (h.cFlux ho hf i j) [i]) hg hc hs
  have he : densityPair (P.divergenceForm F) G = -∫ y,∑ i,∑ j,a i j y := by
    simp only [densityPair,divergenceForm,neg_mul,Finset.sum_mul,integral_neg,a]
    rfl
  rw [he,integral_finsetSum Finset.univ (fun i _ ↦ integrable_finsetSum Finset.univ (fun j _ ↦ hi i j)),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hi i j),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have he' := density_word ho (h.cFlux ho hf i j) hg hc hs [i]
  change -densityPair (diff [i] (P.cFlux F i j)) G = densityPair (P.cFlux F i j) (diff [i] G)
  simp [he']

theorem Good.green_swap (h : P.Good U) (ho : IsOpen U)
    (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) (hs : tsupport F ⊆ U)
    (hg : ContDiff ℝ ∞ G) (hd : HasCompactSupport G) (ht : tsupport G ⊆ U) :
    densityPair (P.divergenceForm F) G = densityPair (P.divergenceForm G) F := by
  rw [h.green ho hf.contDiffOn hg hd ht,h.green ho hg.contDiffOn hf hc hs,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ integral_congr_ae ?_
  filter_upwards with y
  by_cases hy : y ∈ U
  · exact h.flux_swap hy i j
  · have hh (w : Chart n → ℂ) (hw : tsupport w ⊆ U) (l : Fin n) :
        diff [l] w y = 0 := image_eq_zero_of_notMem_tsupport (fun e ↦ hy (hw (diff_support _ _ e)))
    simp [pairTerm,hh F hs,hh G ht]

end Divergence

end ANNS.GreeneWu
