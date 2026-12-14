module

public import ANNS.ChapterI.RadialHessian

/-! # I.8.66. The radial harmonic equation away from a pole. -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff Manifold

namespace ANNS.HarmonicGraph

open InnerProductSpace
open scoped InnerProductSpace Laplacian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

theorem radial_laplacian {g g' : ℝ → ℝ} {g'' : ℝ} {x a : E}
    (hc : ContDiffAt ℝ ∞ (g ∘ radius a) x)
    (hg : ∀ᶠ s in 𝓝 (radius a x),HasDerivAt g (g' s) s)
    (hg' : HasDerivAt g' g'' (radius a x)) :
    Δ (g ∘ radius a) x=4*g''*radius a x+2*g' (radius a x)*Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  simp only [radial_second _ hc hg hg',b.norm_eq_one,one_pow,mul_one,
    Finset.sum_add_distrib,← Finset.mul_sum,b.sum_sq_inner_left,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,radius]
  ring

theorem radial_harmonic {g g' g'' : ℝ → ℝ}
    (hc : ContDiffOn ℝ ∞ g (Ioi 0)) (h₁ : ∀ s,0 < s → HasDerivAt g (g' s) s)
    (h₂ : ∀ s,0 < s → HasDerivAt g' (g'' s) s)
    (h₃ : ∀ s,0 < s → 4*g'' s*s+2*g' s*(Module.finrank ℝ E:ℝ)=0)
    {a x : E} (hx : x ≠ a) : HarmonicAt (g ∘ radius a) x := by
  have hs (y : E) (hy : y ≠ a) : ContDiffAt ℝ ∞ (g ∘ radius a) y :=
    (hc.contDiffAt (isOpen_Ioi.mem_nhds (radius_positive hy))).comp y (radius_smooth a).contDiffAt
  refine ⟨(hs x hx).of_le (by simp),?_⟩
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  have hp := radius_positive hy
  have hg : ∀ᶠ s in 𝓝 (radius a y),HasDerivAt g (g' s) s :=
    (eventually_gt_nhds hp).mono h₁
  exact (radial_laplacian (hs y hy) hg (h₂ _ hp)).trans (h₃ _ hp)

end ANNS.HarmonicGraph
