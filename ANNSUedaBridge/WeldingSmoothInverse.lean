module

public import ANNSUedaBridge.WeldingLoops

/-! # ANNS III.3.11. Inverting a smooth immersion locally. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

open Complex (I)
variable {t : ℝ} {φ ψ : ℝ → ℂ}

theorem inverse_one {F : ℝ → ℝ} (h : ContDiffAt ℝ ∞ F 0) (t : HasDerivAt F 1 0) :
    ∃ G : ℝ → ℝ, ContDiffAt ℝ ∞ G (F 0) ∧ ∀ᶠ x in 𝓝 0, G (F x) = x := by
  have d : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ) 0 := by
    convert t.hasFDerivAt using 1
    ext
    simp
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  exact ⟨_,h.to_localInverse d n,(h.hasStrictFDerivAt d n).eventually_left_inverse⟩

theorem local_parameter (h : ContDiffAt ℝ ∞ φ 0) (p : HasDerivAt φ d 0) (v : d ≠ 0) :
    ∃ G : ℂ → ℝ, ContDiffAt ℝ ∞ G (φ 0) ∧ ∀ᶠ x in 𝓝 0, G (φ x) = x := by
  let u := fun z : ℂ => (z/d).re
  have t : ContDiff ℝ ∞ u :=
    Complex.reCLM.contDiff.comp (f:=fun z : ℂ => z/d) (contDiff_id.div_const _)
  have e : HasDerivAt (u ∘ φ) 1 0 := by
    have i := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (p.div_const d)
    rw [div_self v] at i
    exact i
  obtain ⟨G,b,r⟩ := inverse_one (t.contDiffAt.comp _ h) e
  change ContDiffAt ℝ ∞ G (u (φ 0)) at b
  exact ⟨G ∘ u,b.comp (f:=u) (φ 0) t.contDiffAt,r⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
