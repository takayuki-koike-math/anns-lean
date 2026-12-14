module

public import ANNS.ChapterI.EllipticSymbolInverse
public import ANNS.ChapterI.EllipticDifferenceExtension

/-! # Recovering a section from the local density matrix

After multiplying by a scalar cutoff, inversion gives compact smooth multipliers of the weakly controlled components.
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

variable {U K : Set (Chart n)} {M : Chart n → Fin r → Fin r → ℂ}


structure FrameWeight (U : Set (Chart n)) (M : Chart n → Fin r → Fin r → ℂ) : Prop where
  smooth : ∀ a b,ContDiffOn ℝ ∞ (fun y ↦ M y a b) U
  injective : ∀ y ∈ U,Injective (packMatrix r (M y))

def inverseEntry (M : Chart n → Fin r → Fin r → ℂ) (a b : Fin r) (y : Chart n) : ℂ :=
  (packMatrix r (M y)).inverse (Pi.basisFun ℂ (Fin r) b) a

theorem FrameWeight.inverse_smooth (h : FrameWeight U M) (hU : IsOpen U) (a b : Fin r) :
    ContDiffOn ℝ ∞ (inverseEntry M a b) U := by
  have hc : ContDiffOn ℝ ∞ M U :=
    contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ h.smooth i j
  have hp := (packMatrix r).contDiff.comp_contDiffOn hc
  have hi : ContDiffOn ℝ ∞
      (fun y ↦ (packMatrix r (M y)).inverse (Pi.basisFun ℂ (Fin r) b)) U := by
    intro y hy
    have hin := invertible_of_injective (h.injective y hy)
    have hh : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (packMatrix r (M y)) :=
      hin.contDiffAt_map_inverse
    have hpy : ContDiffAt ℝ ∞ (fun x ↦ packMatrix r (M x)) y :=
      hp.contDiffAt (hU.mem_nhds hy)
    have hd := hh.comp y hpy
    exact (hd.clm_apply contDiffAt_const).contDiffWithinAt
  exact contDiffOn_pi.mp hi a

theorem packMatrix_smul (N : Fin r → Fin r → ℂ) (c : ℂ) (v : Fiber r) :
    packMatrix r N (c • v) = c • packMatrix r N v :=
  (Matrix.of N).toLin'.map_smul c v

theorem FrameWeight.recover (h : FrameWeight U M) (v : Fiber r) {y : Chart n}
    (hy : y ∈ U) (a : Fin r) :
    v a = ∑ b,inverseEntry M a b y * (packMatrix r (M y) v) b := by
  let B := packMatrix r (M y)
  have hB := invertible_of_injective (h.injective y hy)
  have he : v = ∑ b,B v b • B.inverse (Pi.basisFun ℂ (Fin r) b) := by
    apply h.injective y hy
    rw [map_sum]
    simp only [packMatrix_smul,hB.self_apply_inverse,B]
    ext i
    simp [Pi.basisFun_apply,Pi.single_apply]
  calc
    _ = (∑ b,B v b • B.inverse (Pi.basisFun ℂ (Fin r) b)) a := congrFun he a
    _ = _ := by simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,inverseEntry,B,mul_comm]

theorem compact_multiplier {c f : Chart n → ℂ} (hU : IsOpen U)
    (hc : ContDiff ℝ ∞ c) (hcs : HasCompactSupport c) (hs : tsupport c ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun y ↦ c y * f y) ∧ HasCompactSupport (fun y ↦ c y * f y) := by
  have he : U.indicator (fun y ↦ c y * f y) = fun y ↦ c y * f y := by
    funext y
    by_cases hy : y ∈ U
    · exact indicator_of_mem hy _
    · rw [indicator_of_notMem hy,image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hs h)),zero_mul]
  refine ⟨?_,hcs.mul_right⟩
  rw [← he]
  exact LocalCalculus.contDiff_indicator hU (isClosed_tsupport _) hs (hc.contDiffOn.mul hf)
    fun _ _ h ↦ by rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

end ANNS.EllipticLocal
