module

public import ANNS.ChapterI.EllipticApriori
public import ANNS.ChapterI.SobolevSpectralGap
public import ANNS.ChapterI.MetricEllipticDecomposition

/-! # ANNS I.8.31–34 — consequences of real principal-symbol ellipticity

No elliptic estimate, compactness, symmetry or weak regularity is a premise
for finite-dimensionality, closed range, the compact partial inverse or
the strong complement bound. The spectral statement uses actual
self-adjointness and smooth nonnegativity.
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
open ANNS.SmoothFields ANNS.SmoothPartials ANNS.EllipticLocal

open scoped ComplexOrder

variable {n r : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    {B : M → Type*} [∀ x,AddCommGroup (B x)] [∀ x,Module ℂ (B x)]
    [∀ x,TopologicalSpace (B x)] [TopologicalSpace (TotalSpace (Fin r → ℂ) B)]
    [FiberBundle (Fin r → ℂ) B] [VectorBundle ℂ (Fin r → ℂ) B]
    [∀ x,Module ℝ (B x)] [VectorBundle ℝ (Fin r → ℂ) B]
    [ContMDiffVectorBundle ∞ (Fin r → ℂ) B 𝓘(ℝ,Fin n → ℝ)]
    (C : CoordinateCover (E := Fin n → ℝ) (r := r) B)
    (P : SquareSmoothPartition (E := Fin n → ℝ) (fun j ↦ (C.chart j).source))
    {m : ℕ} (Q : C.DifferentialOperator m)

variable [T2Space M] [IsManifold 𝓘(ℝ,Fin n → ℝ) ∞ M]
variable [CompactSpace M]

theorem elliptic_finite_kernel (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    FiniteDimensional ℂ (C.differentialRealization P Q k).ker ∧
    FiniteDimensional ℂ (C.differentialSobolev P Q k).ker ∧ FiniteDimensional ℂ Q.map.ker :=
  let he := C.elliptic_smoothEstimate P Q hm h k
  ⟨C.differentialRealization_kernel_finite P Q hm he,
    C.differentialKernel_finite P Q hm he,C.smoothKernel_finite_of_estimate P Q hm he⟩

theorem elliptic_closedRange (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    IsClosed ((C.differentialRealization P Q k).toFun.range : Set (C.SobolevSpace P k)) :=
  C.differentialRealization_closedRange P Q hm (C.elliptic_smoothEstimate P Q hm h k)

theorem elliptic_compactGreen (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    ∃ G : C.SobolevSpace P k →L[ℂ] C.SobolevSpace P k, IsCompactOperator G ∧
      ∀ f ∈ (C.differentialRealization P Q k).toFun.range,
        (G f,f) ∈ (C.differentialRealization P Q k).graph :=
  C.differential_compactGreen P Q hm (C.elliptic_smoothEstimate P Q hm h k)

theorem elliptic_complement (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : C.SobolevSpace P (k+m),
      C.sobolevLower P (Nat.le_add_right k m) v ∈ (C.differentialRealization P Q k).kerᗮ →
      ‖v‖ ≤ D * ‖C.differentialSobolev P Q k v‖ :=
  C.differential_complement_estimate P Q hm (C.elliptic_smoothEstimate P Q hm h k)

/-- The literal domain formulation of Lemma I.8.33, with no symmetry assumption. -/
theorem elliptic_domain_complement (hm : 0 < m) (h : C.IsElliptic Q) (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : (C.differentialRealization P Q k).domain,
      v.val ∈ (C.differentialRealization P Q k).kerᗮ →
      ∃ u : C.SobolevSpace P (k+m), C.sobolevLower P (Nat.le_add_right k m) u = v.val ∧
        ‖u‖ ≤ D * ‖C.differentialRealization P Q k v‖ := by
  obtain ⟨D,hD,hb⟩ := C.elliptic_complement P Q hm h k
  refine ⟨D,hD,?_⟩
  intro v hv
  have hg : (v.val,C.differentialRealization P Q k v) ∈
      (C.differentialRealization P Q k).graph := (C.differentialRealization P Q k).mem_graph v
  rw [differentialRealization_graph] at hg
  obtain ⟨u,hu⟩ := hg
  have h₁ : C.sobolevLower P (Nat.le_add_right k m) u = v.val := congrArg Prod.fst hu
  have h₂ : C.differentialSobolev P Q k u = C.differentialRealization P Q k v := congrArg Prod.snd hu
  exact ⟨u,h₁,by rw [← h₂]; exact hb u (by rwa [h₁])⟩

theorem elliptic_spectralGap (hm : 0 < m) (h : C.IsElliptic Q)
    (hs : (C.differentialRealization P Q 0).adjoint = C.differentialRealization P Q 0)
    (hp : ∀ f, 0 ≤ inner ℂ (C.sobolevInclusion P 0 f) (C.sobolevInclusion P 0 (Q.map f))) :
    ∃ D : ℝ, 0 < D ∧
      (∀ v : C.SobolevSpace P (0+m), C.sobolevToL2 P (0+m) v ∈
        (C.differentialRealization P Q 0).kerᗮ → ‖v‖ ≤ D * ‖C.differentialSobolev P Q 0 v‖) ∧
      EllipticEstimate.reducedSpectrum (C.sobolevToL2 P (0+m)) (C.differentialSobolev P Q 0) ⊆
        Complex.ofReal '' Ici D⁻¹ :=
  C.differential_spectralGap P Q hm (C.elliptic_smoothEstimate P Q hm h 0) hs hp

end ANNS.SmoothBundle.CoordinateCover
