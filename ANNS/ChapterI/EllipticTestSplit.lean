module

public import ANNS.ChapterI.EllipticFrequencyTests
public import ANNS.ChapterI.EllipticFrequencyBounds

/-! # Exact test decomposition into a frozen image and a low frequency remainder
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

def principalTest (A : Coefficients n r m) (x : Chart n) (g : Fin r → FrequencyTest n)
    (a : Fin r) : L2Chart n :=
  ∑ z : TopIndex n r m,entry A x a z • physicalJet (canonicalWord z.1) (g z.2)

theorem principalTest_fourier (A : Coefficients n r m) (x : Chart n)
    (g : Fin r → FrequencyTest n) (a : Fin r) :
    chartFourier n (principalTest A x g a) =ᵐ[volume] fun y ↦
      angularUnit ^ m * symbol A x (realCovector (flatten n y)) (fun b ↦ (g b).val.val y) a := by
  rw [principalTest,map_sum]
  refine (sum_ae volume _ _
    (fun z y ↦ entry A x a z * (angularUnit ^ m *
      monomial z.1 (realCovector (flatten n y)) * (g z.2).val.val y)) ?_).trans ?_
  · intro z
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (entry A x a z)
      (chartFourier n (physicalJet (canonicalWord z.1) (g z.2))),
      physicalJet_index z.1 (g z.2)] with y hy hz
    rw [hy,Pi.smul_apply,hz,smul_eq_mul]
  · filter_upwards with y
    rw [symbol_apply,Fintype.sum_prod_type,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold entry
    ring

theorem split_frequency (h : EllipticAt A x) (g : Fin r → FrequencyTest n) (a : Fin r) :
    chartFourier n (principalTest A x (highData h g) a + physicalJet [] (lowData (g a))) =
    compactL2 volume (g a) := by
  rw [map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (chartFourier n (principalTest A x (highData h g) a))
    (chartFourier n (physicalJet [] (lowData (g a)))),
    principalTest_fourier A x (highData h g) a,physicalJet_transform [] (lowData (g a)),
    compactL2_ae volume (g a)] with y h₁ h₂ h₃ h₄
  rw [h₁,Pi.add_apply,h₂,h₃,h₄]
  change angularUnit ^ m * symbol A x _ (preimageValue A x g y) a +
    1 * (lowFrequency y * (g a).val.val y) = (g a).val.val y
  rw [preimageValue_symbol h]
  ring

theorem physicalJet_norm (g : FrequencyTest n) :
    ‖physicalJet [] g‖ = ‖compactL2 volume g‖ := by
  rw [← (chartFourier n).norm_map]
  apply congrArg norm
  apply Lp.ext
  filter_upwards [physicalJet_transform [] g,compactL2_ae volume g] with y hy hz
  rw [hy,hz]
  exact one_mul _

end ANNS.EllipticLocal
