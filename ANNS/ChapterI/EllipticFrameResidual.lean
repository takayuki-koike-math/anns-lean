module

public import ANNS.ChapterI.EllipticFrameTests

/-! # The weak residual in a chart is obtained directly from orthogonality to the smooth image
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
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : C.SobolevSpace P 0 ≃L[ℂ] H)

variable {U K : Set (Chart n)} {ψ : Fin r → ℕ → Chart n → ℂ}
    {D : Chart n → Fin r → Fin r → ℂ} [T2Space M]

theorem frame_weak_residual (i : P.Index) (hU : IsOpen U) (hu : U ⊆ C.weightWindow P i)
    (hD : FrameWeight U D) (he : C.FrameFormula P e (P.chart i) U D)
    {s : ℕ → C.compatible} {y : H}
    (hr : ∀ p : ℕ,Tendsto (fun t ↦ ((stepSize t : ℂ)⁻¹ ^ p) •
      (e (C.sobolevInclusion P 0 (s t)) - y)) atTop (𝓝 0))
    (hy : ∀ g : C.compatible, inner ℂ y (e (C.sobolevInclusion P 0 (Q.map g))) = 0) :
    RapidWeak U (adjointTerms (Q.coefficients (P.chart i))
      (weightedData D (fun a t z ↦ C.coordinateValue (s t) (P.chart i) z a))) := by
  intro ψ ht p
  obtain ⟨K,hk,hK,g,hg⟩ := C.lift_interior_tests P Q i hu ht
  have hh := C.frame_test_energy P Q e i hu hD he ht hk hK hg
  have hA := fun z a b ↦ (Q.smooth (P.chart i) z a b).mono (hu.trans inter_subset_left)
  let F := fun a t z ↦ C.coordinateValue (s t) (P.chart i) z a
  have hf (a t) : ContDiffOn ℝ ∞ (F a t) U :=
    ((s t).val (P.chart i) a).property.1.mono (hu.trans inter_subset_left)
  obtain ⟨hb,L,hL,hl,hψ⟩ := ht
  refine (null_against_energy (hr p) hh).congr' ?_
  filter_upwards [hg,hψ] with t h₁ h₂
  rw [inner_smul_left,inner_sub_left,hy,sub_zero,map_pow,map_inv₀,Complex.conj_ofReal,
    he K hk hK _ _ h₁.1,weakSum_integral hU hL hl hA
      (fun a ↦ hD.action hf a t) (fun b ↦ (hb b).smooth t) h₂]
  apply congrArg ((stepSize t : ℂ)⁻¹ ^ p * ·)
  apply Finset.sum_congr rfl
  intro a _
  rw [h₁.2 a]
  rfl

end ANNS.SmoothBundle.CoordinateCover
