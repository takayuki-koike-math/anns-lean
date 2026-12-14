module

public import ANNS.ChapterI.EllipticTestBounds

/-! # A dual estimate using two families of smooth tests

Approximate each normalized L² direction in frequency space within one quarter. All constants remain independent of the vector being tested.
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

open scoped FourierTransform SchwartzMap RealInnerProductSpace ComplexConjugate
variable {n r m : ℕ} {A : Coefficients n r m} {x : Chart n}

def unitTest (v : L2Chart n) := ((‖v‖ : ℂ)⁻¹) • v

theorem unitTest_norm (v : L2Chart n) : ‖unitTest v‖ ≤ 1 := by
  rw [unitTest,norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  by_cases h : v = 0
  · simp [h]
  · exact (inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)).le

theorem inner_unitTest (v : L2Chart n) : inner ℂ v (unitTest v) = ‖v‖ := by
  rw [unitTest,inner_smul_right,inner_self_eq_norm_sq_to_K]
  by_cases h : v = 0
  · simp [h]
  · have h' := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
    field_simp
    rfl

theorem unitTest_near (v : L2Chart n) :
    ∃ g : FrequencyTest n, ‖compactL2 volume g‖ ≤ 2 ∧
       ‖chartFourier n (unitTest v) - compactL2 volume g‖ ≤ 1/4 := by
  obtain ⟨g,hg⟩ := Metric.denseRange_iff.mp (compactL2_dense volume)
    (chartFourier n (unitTest v)) (1/4) (by norm_num)
  rw [dist_eq_norm] at hg
  refine ⟨g,?_,hg.le⟩
  have ht := norm_sub_norm_le (compactL2 volume g) (chartFourier n (unitTest v))
  rw [norm_sub_rev,(chartFourier n).norm_map] at ht
  linarith [unitTest_norm v]

def vectorNorm (v : Fin r → L2Chart n) := ∑ a, ‖v a‖

def pairing (v f : Fin r → L2Chart n) := ∑ a,inner ℂ (v a) (f a)

theorem pairing_le (v f : Fin r → L2Chart n) {D : ℝ} (h : ∀ a,‖f a‖ ≤ D) :
    ‖pairing v f‖ ≤ vectorNorm v * D := by
  unfold pairing vectorNorm
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (h a) (norm_nonneg _)))

theorem pairing_add (v f g : Fin r → L2Chart n) :
    pairing v (fun a ↦ f a + g a) = pairing v f + pairing v g := by
  simp only [pairing,inner_add_right,Finset.sum_add_distrib]

theorem norming_split (h : EllipticAt A x) (v : Fin r → L2Chart n) :
    ∃ g : Fin r → FrequencyTest n,(∀ a, ‖compactL2 volume (g a)‖ ≤ 2) ∧
      vectorNorm v ≤ vectorNorm v * (1/4) +
        (‖pairing v (principalTest A x (highData h g))‖ +
         ‖pairing v (fun a ↦ physicalJet [] (lowData (g a)))‖) := by
  choose g hg he using fun a ↦ unitTest_near (v a)
  let f := principalTest A x (highData h g)
  let l := fun a ↦ physicalJet [] (lowData (g a))
  let e := fun a ↦ unitTest (v a) - (f a + l a)
  have h₁ (a) : ‖e a‖ ≤ 1/4 := by
    rw [← (chartFourier n).norm_map]
    unfold e f l
    rw [map_sub,split_frequency]
    exact he a
  have h₂ : (vectorNorm v : ℂ) = pairing v e + (pairing v f + pairing v l) := by
    rw [← pairing_add,← pairing_add]
    simp only [pairing,e,sub_add_cancel,inner_unitTest,vectorNorm,Complex.ofReal_sum]
  refine ⟨g,hg,?_⟩
  calc
    _ = ‖pairing v e + (pairing v f + pairing v l)‖ := by
      rw [← h₂,Complex.norm_of_nonneg (show 0 ≤ vectorNorm v by unfold vectorNorm; positivity)]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add (pairing_le v e h₁) (norm_add_le _ _))

end ANNS.EllipticLocal
