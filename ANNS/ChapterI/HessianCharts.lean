module

public import ANNS.ChapterI.HessianMatrix
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! # Hessian congruence in arbitrary smooth local coordinates, ANNS I.8.10

A coordinate system is an open partial homeomorphism, smooth in both directions.
Criticality is the vanishing first derivative in the first coordinate system;
the second coordinate system is not assumed to have the same Hessian or derivative.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Function
open scoped ContDiff Topology Manifold

namespace ANNS.HessianCoordinateChange

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]

theorem chart_matrices_congruent (a b : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 a a.source)
    (hai : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 a.symm a.target)
    (hb : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 b b.source)
    (hbi : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 b.symm b.target)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) 2 f)
    {p : M} (hpa : p ∈ a.source) (hpb : p ∈ b.source)
    (hcrit : fderiv ℝ (f ∘ a.symm) (a p)=0) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ,IsUnit J ∧
      (bilinear (f ∘ b.symm) (b p)).toMatrix' =
        J.transpose * (bilinear (f ∘ a.symm) (a p)).toMatrix' * J := by
  let e := b.symm.trans a
  have hs : e.source=b.target ∩ b.symm ⁻¹' a.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source]
  have ht : e.target=a.target ∩ a.symm ⁻¹' b.source := by
    dsimp only [e]
    rw [OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target]
  have hx : b p ∈ e.source := by
    rw [hs]
    exact ⟨b.map_source hpb,by simpa only [mem_preimage,b.left_inv hpb] using hpa⟩
  have hep : e (b p)=a p := by
    change a (b.symm (b p))=a p
    rw [b.left_inv hpb]
  have he : ContDiffOn ℝ 2 e e.source := by
    have hbs : e.source ⊆ b.target := by rw [hs]; exact inter_subset_left
    have hba : MapsTo b.symm e.source a.source := by rw [hs]; exact fun _ hy ↦ hy.2
    exact (ha.comp (hbi.mono hbs) hba).contDiffOn
  have hi : ContDiffOn ℝ 2 e.symm e.target := by
    have has : e.target ⊆ a.target := by rw [ht]; exact inter_subset_left
    have hab : MapsTo a.symm e.target b.source := by rw [ht]; exact fun _ hy ↦ hy.2
    exact (hb.comp (hai.mono has) hab).contDiffOn
  have hfx : ContDiffOn ℝ 2 (f ∘ a.symm) e.target :=
    (hf.comp_contMDiffOn (hai.mono (by rw [ht]; exact inter_subset_left))).contDiffOn
  have hc : fderiv ℝ (f ∘ a.symm) (e (b p))=0 := by rwa [hep]
  obtain ⟨J,hJ,hmat⟩ := matrix_congruent e hfx he hi hx hc
  have heq : (f ∘ b.symm) =ᶠ[𝓝 (b p)] ((f ∘ a.symm) ∘ e) := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    change f (b.symm y)=f (a.symm (a (b.symm y)))
    rw [hs] at hy
    rw [a.left_inv hy.2]
  have hh : bilinear (f ∘ b.symm) (b p)=bilinear ((f ∘ a.symm) ∘ e) (b p) := by
    have hd := (heq.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
    apply LinearMap.ext
    intro u
    apply LinearMap.ext
    intro w
    change hessian (f ∘ b.symm) (b p) u w = hessian ((f ∘ a.symm) ∘ e) (b p) u w
    unfold hessian
    rw [hd]
  exact ⟨J,hJ,by rw [hh,hmat,hep]⟩

theorem coordinate_derivative_zero (a : OpenPartialHomeomorph M (Fin n → ℝ))
    (hai : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 a.symm a.target)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) 2 f)
    {p : M} (hp : p ∈ a.source) (hcrit : mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f p=0) :
    fderiv ℝ (f ∘ a.symm) (a p)=0 := by
  have had := (hai.contMDiffAt (a.open_target.mem_nhds (a.map_source hp))).mdifferentiableAt
    (by norm_num)
  have hd0 : HasMFDerivAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f p 0 := by
    rw [← hcrit]
    exact (hf.mdifferentiable (by norm_num) p).hasMFDerivAt
  have hd0' : HasMFDerivAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f (a.symm (a p)) 0 := by
    rw [a.left_inv hp]
    exact hd0
  have hc : HasMFDerivAt 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) (f ∘ a.symm) (a p) 0 := by
    convert hd0'.comp (a p) had.hasMFDerivAt using 1
    exact (ContinuousLinearMap.zero_comp _).symm
  have hc' : HasFDerivAt (f ∘ a.symm) (0 : (Fin n → ℝ) →L[ℝ] ℝ) (a p) := by
    convert! hc.hasFDerivAt using 1
  exact hc'.fderiv

theorem chart_matrices_congruent_at_critical (a b : OpenPartialHomeomorph M (Fin n → ℝ))
    (ha : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 a a.source)
    (hai : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 a.symm a.target)
    (hb : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 b b.source)
    (hbi : ContMDiffOn 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,Fin n → ℝ) 2 b.symm b.target)
    {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) 2 f)
    {p : M} (hpa : p ∈ a.source) (hpb : p ∈ b.source)
    (hcrit : mfderiv 𝓘(ℝ,Fin n → ℝ) 𝓘(ℝ,ℝ) f p=0) :
    ∃ J : Matrix (Fin n) (Fin n) ℝ,IsUnit J ∧
      (bilinear (f ∘ b.symm) (b p)).toMatrix' =
        J.transpose * (bilinear (f ∘ a.symm) (a p)).toMatrix' * J :=
  chart_matrices_congruent a b ha hai hb hbi hf hpa hpb
    (coordinate_derivative_zero a hai hf hpa hcrit)

end ANNS.HessianCoordinateChange
