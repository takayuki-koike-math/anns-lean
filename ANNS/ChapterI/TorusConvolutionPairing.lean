module

public import ANNS.ChapterI.TorusSmoothConvolution
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Prod

/-! # Actual Fubini pairing for periodic L2 convolution

The skew product (y,t) -> (y,t-q(y)) preserves Euclidean times torus Haar
measure. This proves the integrability required to compare pointwise and
Bochner smoothing against all continuous L2 test functions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ENNReal ContDiff ComplexConjugate

namespace ANNS.TorusL2

theorem translation_product (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × Torus n ↦ (p.1,p.2-quotientMap n p.1))
      (volume.prod (haar n)) (volume.prod (haar n)) :=
  (MeasurePreserving.id volume).skew_product
    (continuous_snd.sub ((quotientMap_continuous n).comp continuous_fst)).measurable
    (Eventually.of_forall (fun y ↦ (measurePreserving_sub_right (haar n) (quotientMap n y)).map_eq))

theorem convolution_integrable {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hθ : Integrable θ) (u : Space n) :
    Integrable (fun p : (Fin n → ℝ) × Torus n ↦ θ p.1 • u (p.2-quotientMap n p.1))
      (volume.prod (haar n)) :=
  (translation_product n).integrable_comp_of_integrable
    (hθ.smul_prod ((Lp.memLp u).integrable (by norm_num)))

def test {n : ℕ} (φ : C(Torus n,ℂ)) : Space n →L[ℂ] ℂ :=
  innerSL ℂ (ContinuousMap.toLp 2 (haar n) ℂ φ)

theorem test_apply {n : ℕ} (φ : C(Torus n,ℂ)) (u : Space n) :
    test φ u=∫ t,conj (φ t)*u t ∂haar n := by
  change inner ℂ (ContinuousMap.toLp 2 (haar n) ℂ φ) u=_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.coeFn_toLp (p := 2) (𝕜 := ℂ) (haar n)] with t ht
  rw [ht]
  simp [RCLike.inner_apply,mul_comm]

theorem convolution_test {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hθ : Integrable θ) (u : Space n) (φ : C(Torus n,ℂ)) :
    (∫ t,conj (φ t)*convolution θ u t ∂haar n)=
      ∫ y,θ y • (∫ t,conj (φ t)*u (t-quotientMap n y) ∂haar n) := by
  have hj : Integrable (fun p : (Fin n → ℝ) × Torus n ↦
      conj (φ p.2)*(θ p.1 • u (p.2-quotientMap n p.1))) (volume.prod (haar n)) :=
    (convolution_integrable hθ u).bdd_mul (φ.continuous.star.comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall (fun p ↦ by simpa using φ.norm_coe_le_norm p.2))
  calc
    _ = ∫ t,∫ y,conj (φ t)*(θ y • u (t-quotientMap n y)) ∂volume ∂haar n := by
      simp only [convolution,integral_const_mul]
    _ = ∫ y,∫ t,conj (φ t)*(θ y • u (t-quotientMap n y)) ∂haar n ∂volume :=
      integral_integral_swap hj.swap
    _ = _ := by
      congr 1
      funext y
      rw [← integral_smul]
      congr 1
      funext t
      simp only [mul_smul_comm]

theorem mollify_test {n : ℕ} {θ : (Fin n → ℝ) → ℝ}
    (hc : Continuous θ) (hs : HasCompactSupport θ) (u : Space n) (φ : C(Torus n,ℂ)) :
    test φ (mollify n θ u)=
      ∫ y,θ y • (∫ t,conj (φ t)*u (t-quotientMap n y) ∂haar n) := by
  have hi : Integrable (fun y ↦ θ y • L2Translations.shift (haar n) (quotientMap n y) u) :=
    (hc.smul ((L2Translations.shift_continuous (haar n) u).comp (quotientMap_continuous n))).integrable_of_hasCompactSupport hs.smul_right
  change test φ (∫ y,θ y • L2Translations.shift (haar n) (quotientMap n y) u)=_
  rw [← (test φ).integral_comp_comm hi]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [ContinuousLinearMap.map_smul_of_tower,test_apply]
  congr 1
  apply integral_congr_ae
  filter_upwards [L2Translations.shift_ae (haar n) (quotientMap n y) u] with t ht
  simp only [ht,sub_eq_add_neg,add_comm]

end ANNS.TorusL2
