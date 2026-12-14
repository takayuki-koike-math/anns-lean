module

public import ANNS.ChapterI.EllipticSymbolInverse
public import ANNS.ChapterI.EllipticFrequencyCutoff
public import ANNS.ChapterI.CompactSmoothL2Density

/-! # High frequency preimages for compact smooth frequency data

The cutoff vanishes identically near zero. Inversion is used only where the symbol is invertible.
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

abbrev FrequencyTest (n : ℕ) := compactSubmodule (Euclidean n)

def preimageValue (A : Coefficients n r m) (x : Chart n) (g : Fin r → FrequencyTest n)
    (y : Euclidean n) : Fiber r :=
  (frozenSymbol A x y).inverse
    (((angularUnit ^ m)⁻¹ * (1 - lowFrequency y)) • (fun a ↦ (g a).val.val y))

theorem preimageValue_zero (g : Fin r → FrequencyTest n) {y : Euclidean n}
    (hy : ‖flatten n y‖ ≤ 1) : preimageValue A x g y = 0 := by
  rw [preimageValue,lowFrequency_one hy,sub_self,mul_zero,zero_smul,map_zero]

theorem preimageValue_smooth (h : EllipticAt A x) (g : Fin r → FrequencyTest n) :
    ContDiff ℝ ∞ (preimageValue A x g) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst y
    apply (contDiffAt_const (c := (0 : Fiber r))).congr_of_eventuallyEq
    have ht : Tendsto (fun z ↦ ‖flatten n z‖) (𝓝 0) (𝓝 0) := by
      simpa using ((flatten n).continuous.tendsto 0).norm
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with z hz
    exact preimageValue_zero g hz.le
  · have hg : ContDiff ℝ ∞ (fun z a ↦ (g a).val.val z) :=
      contDiff_pi.mpr fun a ↦ smooth _ _ _
    exact (frozenSymbol_inverse_smooth h hy).clm_apply
      ((contDiff_const.mul (contDiff_const.sub lowFrequency_smooth)).smul hg).contDiffAt

theorem preimageValue_compact (A : Coefficients n r m) (x : Chart n)
    (g : Fin r → FrequencyTest n) (b : Fin r) :
    HasCompactSupport (fun y ↦ preimageValue A x g y b) := by
  let K := ⋃ a,tsupport (g a).val.val
  have hK : IsCompact K := isCompact_iUnion fun a ↦ (g a).property
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hK.isClosed
  intro y hy
  by_contra hn
  have hz : (fun a ↦ (g a).val.val y) = (0 : Fiber r) :=
    funext fun a ↦ image_eq_zero_of_notMem_tsupport (fun h ↦ hn (mem_iUnion.mpr ⟨a,h⟩))
  apply hy
  dsimp only
  rw [preimageValue,hz,smul_zero,map_zero]
  rfl

theorem preimageValue_symbol (h : EllipticAt A x) (g : Fin r → FrequencyTest n)
    (y : Euclidean n) (a : Fin r) :
    angularUnit ^ m * symbol A x (realCovector (flatten n y)) (preimageValue A x g y) a =
      (1 - lowFrequency y) * (g a).val.val y := by
  by_cases hy : y = 0
  · subst y
    rw [preimageValue_zero g (by simp),map_zero,Pi.zero_apply,mul_zero,
      lowFrequency_one (by simp),sub_self,zero_mul]
  rw [← frozenSymbol_apply,preimageValue,(frozenSymbol_invertible h hy).self_apply_inverse,
    Pi.smul_apply,smul_eq_mul,mul_assoc ((angularUnit ^ m)⁻¹),mul_inv_cancel_left₀
      (pow_ne_zero m angularUnit_ne)]

end ANNS.EllipticLocal
