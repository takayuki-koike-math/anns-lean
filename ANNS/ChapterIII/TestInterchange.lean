module

public import ANNS.ChapterIII.ContinuousTestFamilies

/-! # ANNS III.2.118. Distributions commute with the integral of a supported family -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 210000

namespace ANNS.ChapterIII.LocalDolbeault

open MeasureTheory Metric TopologicalSpace Function Filter Set ComplexTangent Bidegree
open scoped Topology ContDiff Convolution ComplexConjugate Classical TensorProduct
open OneOne Wirtinger

variable {n p q : ℕ} {Ω U V : Opens (H n)}
    {x y z : H n} {f g : H n → ℂ} {i j : Fin n}

namespace Regularization
open Plurisubharmonic Plurisubharmonic.Mollifier Plurisubharmonic.Representation

set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {K : Compacts (H n)}

def evaluate (z : H n) : Stage K →L[ℝ] ℂ where
  toFun φ := φ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const z

theorem integral_interchange (L : Stage K →L[ℂ] ℂ)
    {F G : H n → Stage K}
    (hf : Continuous F) (hg : Continuous G)
    (hc : HasCompactSupport F) (hk : HasCompactSupport G)
    (he : ∀ z,(∫ x,F x z) = ∫ x,G x z) :
    (∫ x,L (F x)) = ∫ x,L (G x) := by
  let : CompleteSpace (Stage K) := ANNS.SmoothVectorSupported.completeSpace K
  obtain ⟨u,hu⟩ := pettis hf hc
  obtain ⟨v,hv⟩ := pettis hg hk
  have eu : u = v := by
    apply ContDiffMapSupportedIn.ext
    intro z
    change evaluate z u = evaluate z v
    rw [hu,hv]
    exact he z
  exact ((hu (L.restrictScalars ℝ)).symm.trans (by rw [eu])).trans (hv (L.restrictScalars ℝ))

abbrev carrier (χ : Test Ω) : Compacts (H n) := ⟨tsupport χ,χ.hasCompactSupport⟩

def pairing (T : Current Ω) (χ : Test Ω) : Stage (carrier χ) →L[ℂ] ℂ :=
  T.comp (TestFunction.ofSupportedInCLM ℂ χ.tsupport_subset)

def mult (χ : Test Ω) (f : H n → ℂ) (hf : ContDiff ℝ ∞ f) : Stage (carrier χ) where
  toFun z := χ z * f z
  contDiff' := χ.contDiff.mul hf
  zero_on_compl' := fun {z} hz ↦ show χ z * f z = 0 from mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hz) _

theorem mult_apply (χ : Test Ω) (f : H n → ℂ) (hf : ContDiff ℝ ∞ f) (z : H n) :
    mult χ f hf z = χ z * f z := rfl

theorem paired (T : Current Ω) (χ : Test Ω) (φ : Test Ω) (f : H n → ℂ)
    (hf : ContDiff ℝ ∞ f) (h : ∀ z,χ z * f z = φ z) :
    pairing T χ (mult χ f hf) = T φ := by
  apply congrArg T
  apply TestFunction.ext
  exact h

end Regularization

end ANNS.ChapterIII.LocalDolbeault
