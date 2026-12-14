module

public import ANNS.ChapterI.EllipticDualScalar

/-! # The dual top-order perturbation estimate on compact carriers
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

def testTop (A : Coefficients n r m) (F ψ : Fin r → Chart n → ℂ) :=
  ∑ a, ∑ z : TopIndex n r m,
    testPair (F a) (fun y ↦ entry A y a z * diff (canonicalWord z.1) (ψ z.2) y)

def values (v : Fin r → Cut n) : Fin r → L2Chart n := fun a ↦ jet (zeroIndex n) (v a)
def raw (v : Fin r → Cut n) (a : Fin r) : Chart n → ℂ := (v a).val.val

theorem values_ae (v : Fin r → Cut n) (a : Fin r) :
    values v a =ᵐ[volume] raw v a := jet_value _

theorem pairing_low (v : Fin r → Cut n) (g : Fin r → FrequencyTest n) :
    pairing (values v) (fun a ↦ physicalJet [] (g a)) =
      ∑ a,testPair (raw v a) (physical (g a)) := by
  exact Finset.sum_congr rfl fun a _ ↦
    (testPair_eq_inner (values_ae v a) (physicalJet_ae [] (g a))).symm

theorem pairing_top (A : Coefficients n r m) (x : Chart n) (v : Fin r → Cut n)
    (g : Fin r → FrequencyTest n) :
    pairing (values v) (principalTest A x g) = ∑ a,∑ z : TopIndex n r m,
      testPair (raw v a) (fun y ↦ entry A x a z * diff (canonicalWord z.1) (physical (g z.2)) y) := by
  apply Finset.sum_congr rfl
  intro a _
  rw [principalTest,inner_sum]
  apply Finset.sum_congr rfl
  intro z _
  symm
  apply testPair_eq_inner (values_ae v a)
  filter_upwards [Lp.coeFn_smul (entry A x a z) (physicalJet (canonicalWord z.1) (g z.2)),
    physicalJet_ae (canonicalWord z.1) (g z.2)] with y hy hz
  rw [hy,Pi.smul_apply,hz,smul_eq_mul]

theorem pairing_perturb {K : Set (Chart n)} {δ : ℝ} (hδ : 0 ≤ δ)
    (ho : Oscillation A x K δ) (hA : ∀ a z,Continuous (fun y ↦ entry A y a z))
    (v : Fin r → Cut n) (hv : ∀ a,tsupport (raw v a) ⊆ K)
    (g : Fin r → FrequencyTest n) {D : ℝ}
    (hg : ∀ z : TopIndex n r m, ‖physicalJet (canonicalWord z.1) (g z.2)‖ ≤ D) :
    ‖pairing (values v) (principalTest A x g) -
      testTop A (raw v) (fun b ↦ physical (g b))‖ ≤
      vectorNorm (values v) * (δ * ∑ _z : TopIndex n r m,D) := by
  rw [pairing_top,testTop,← Finset.sum_sub_distrib,vectorNorm,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro a _
  rw [← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  have h₁ := scalar_perturb hδ (values_ae v a) (physicalJet_ae (canonicalWord z.1) (g z.2))
    (smooth _ _ (v a).val).continuous (diff_smooth_global _ (physical_smooth _)).continuous
    (hA a z) (v a).property (hv a) (entry A x a z) (fun y hy ↦ ho y hy a z)
  exact h₁.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg z) hδ)
    (norm_nonneg _))

end ANNS.EllipticLocal
