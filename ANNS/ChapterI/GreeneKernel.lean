module

public import ANNS.ChapterI.GreeneWeyl
public import ANNS.ChapterI.GreenePairing

/-! # Scalar elliptic kernels are closed for compact convergence, by I.8.40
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
open Module

open EllipticLocal CoordinatePDE

variable {n m : ℕ} {U K : Set (Chart n)} {A : Coefficients n 1 m}
variable {M : Type*} [TopologicalSpace M] {H : Submodule ℝ C(M,ℝ)} {k : ℕ}
variable {φ : Chart n → M}

def Solves (A : Coefficients n 1 m) (U : Set (Chart n)) (φ : Chart n → M) (f : C(M,ℝ)) :=
  ContDiffOn ℝ ∞ (f ∘ φ) U ∧
    ∀ b,EqOn (runSystem A (fun _ y ↦ (f (φ y) : ℂ)) b) 0 U

theorem solves_iff (ho : IsOpen U) (ha : SmoothCoefficients U A) (he : ∀ x ∈ U,EllipticAt A x)
    (hφ : ContinuousOn φ U) (f : C(M,ℝ)) :
    Solves A U φ f ↔ Weak U A (fun y ↦ (f (φ y) : ℂ)) := by
  rw [weak_classical (u := fun y ↦ (f (φ y) : ℂ)) ho ha he ((Complex.continuous_ofReal.comp f.continuous).comp_continuousOn hφ)]
  constructor
  · rintro ⟨hu,h⟩
    exact ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn hu,h⟩
  · rintro ⟨hu,h⟩
    exact ⟨Complex.reCLM.contDiff.comp_contDiffOn hu,h⟩

theorem closed_solutions [LocallyCompactSpace M] [SecondCountableTopology M]
    (ho : IsOpen U) (ha : SmoothCoefficients U A) (he : ∀ x ∈ U,EllipticAt A x)
    (hφ : ContinuousOn φ U) : IsClosed {f : C(M,ℝ) | Solves A U φ f} := by
  simp only [solves_iff ho ha he hφ,Weak,ofPred_forall]
  refine isClosed_iInter fun L ↦ isClosed_iInter fun hl ↦ isClosed_iInter fun hL ↦
    isClosed_iInter fun ψ ↦ isClosed_iInter fun hf ↦ isClosed_iInter fun hs ↦ ?_
  exact isClosed_eq (pairing_continuous ho hL hl hφ
    (smooth_transpose_test ho ha hl hL hf hs 0).continuous
    (transpose_support A hL.isClosed hs 0)) continuous_const

end ANNS.GreeneWu
