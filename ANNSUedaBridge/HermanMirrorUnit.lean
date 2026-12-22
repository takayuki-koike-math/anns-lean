module

public import ANNSUedaBridge.HermanMirrorPullback

/-! # ANNS III.3.11. The real change of variables at period one. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
structure UnitCorrection (r M : ℝ) (F G K : ℂ → ℂ) : Prop where
  near : ∀ z : ℂ, ‖K z-z‖ ≤ r*(8*M)
  shift : ∀ z : ℂ, K (z + 1) = K z + 1
  mirror : ∀ z : ℂ, K (conj z) = conj (K z)
  pullback : ∀ (z : ℂ) (J : ℂ → ℂ), CanStraighten r F G J (K z) →
    DifferentiableAt ℂ (J ∘ K) z

theorem unit_correction (s : 0 < r) (d : Source 1 M F) (e : Source 1 M G)
    (m : M ≤ 1/16) : ∃ K, UnitCorrection r M F G K := by
  obtain ⟨P,p⟩ := real_correction (inv_pos.mpr s) (compressed_source s d)
    (compressed_source s e) m
  refine ⟨restore r P,p.restore_near s,p.restore_shift s,p.restore_mirror,?_⟩
  rintro z J ⟨_,_,h,l⟩
  exact p.restore_pullback h l

theorem UnitCorrection.real {K : ℂ → ℂ} (p : UnitCorrection r M F G K) (x : ℝ) :
    K x = ((K x).re:ℂ) := by
  have t := p.mirror x
  rw [conj_ofReal] at t
  have l := congrArg Complex.im t
  simp only [conj_im] at l
  apply Complex.ext <;> simp [show (K x).im = 0 by linarith]
end Herman
end
end ANNS.ChapterIII.Dynamics
