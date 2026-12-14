module

public import ANNS.ChapterI.EllipticCutPairing

/-! # A global bound for the mass of every cut of a representative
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

namespace ANNS.SmoothBundle.CoordinateCover
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal CoordinatePDE

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,NormedAddCommGroup (B x)] [∀ x,NormedSpace ℂ (B x)]
    [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (g : HermitianMetric.ContinuousMetric (Fin r → ℂ) B)
open scoped ComplexConjugate
variable [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
variable [T2Space M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
    [IsLocallyFiniteMeasure μ]
variable {a b : M → ℝ} (ha : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a)
    (hb : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ b)

theorem cut_self_bound (hc : HasCompactSupport a) (h₀ : ∀ x,a x ∈ Icc 0 1)
    (s : C.compatible) (L : C.compactSections →ₗ[ℂ] ℂ) {c : ℝ} (h : 0 ≤ c)
    (hL : ∀ f, ‖L f‖^2 ≤ c * (C.paired g μ f.val f.val).re)
    (hr : ∀ f : C.compactSections,L f = C.paired g μ s f.val) :
    (C.paired g μ (C.realCut ha s) (C.realCut ha s)).re ≤ c := by
  let t := C.realCut ha s
  have ht : C.TestOn univ t := C.realCut_test ha hc (subset_univ _) _
  let u : C.compactSections := ⟨C.realCut ha t,
    testOn_univ.mp (C.realCut_test ha hc (subset_univ _) _)⟩
  have hu : L u = C.paired g μ t t := (hr u).trans (C.paired_cut g μ ha s t).symm
  have h₁ := (hL u).trans (mul_le_mul_of_nonneg_left (C.paired_cut_le g μ ha t ht hc h₀) h)
  rw [hu] at h₁
  have h₂ := C.paired_nonneg g μ ht
  change (C.paired g μ t t).re ≤ c
  nlinarith [pow_le_pow_left₀ h₂ (Complex.re_le_norm (C.paired g μ t t)) 2]

open scoped Bundle
variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)]

def SmallCutoffs (n : ℕ) (X : Type*) [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    [RiemannianBundle (fun x : X ↦ TangentSpace 𝓘(ℝ,Fin n → ℝ) x)] : Prop :=
  ∀ K : Set X,IsCompact K → ∀ ε : ℝ,0 < ε →
    ∃ a : X → ℝ,ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ) ∞ a ∧ HasCompactSupport a ∧
      (∀ x ∈ K,a x = 1) ∧ ∀ x,‖scalarDerivative (n := n) a x‖ ≤ ε

omit [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsLocallyFiniteMeasure μ] in
theorem small_cutoff_bound {ε : ℝ} (hd : ∀ x,‖scalarDerivative (n := n) a x‖ ≤ ε)
    (h : ∀ x ∈ tsupport a,b x = 1) (x : M) :
    ‖scalarDerivative (n := n) a x‖^2 ≤ ε^2 * (b x)^2 := by
  by_cases hx : x ∈ tsupport a
  · rw [h x hx,one_pow,mul_one]
    exact pow_le_pow_left₀ (scalarDerivative (n := n) a x).opNorm_nonneg (hd x) 2
  have he : a =ᶠ[𝓝 x] (fun _ ↦ 0) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hz : scalarDerivative (n := n) a x = 0 := by
    unfold scalarDerivative
    rw [he.mfderiv_eq,mfderiv_const]
    ext; simp
  rw [hz,ContinuousLinearMap.opNorm_zero,zero_pow (by decide : 2 ≠ 0)]
  positivity

end ANNS.SmoothBundle.CoordinateCover
