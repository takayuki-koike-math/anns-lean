module

public import ANNS.ChapterIII.HopfAtlas
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! # ANNS III.2.129. Smooth polar coordinates on punctured Euclidean two-space over the complex numbers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter
open scoped ContDiff Manifold

def domain : TopologicalSpace.Opens E := ⟨{0}ᶜ,isClosed_singleton.isOpen_compl⟩
theorem dimension : Fact (Module.finrank ℝ E = 3 + 1) := by
  constructor
  rw [← Module.finrank_mul_finrank ℝ ℂ E,Complex.finrank_real_complex]
  simp [E]

attribute [local instance] dimension
local notation "𝕊" => (ModelWithCorners.prod (𝓡 3) (𝓡 1))

theorem direction : ContMDiff 𝓘(ℝ,E) (𝓡 3) ∞
    (fun z : domain ↦ (polar.symm z).1) := by
  have h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞
      (fun z : domain ↦ (polar.symm z).1.val) := by
    intro z
    apply contMDiffAt_subtype_iff (f := fun w : E ↦ (1 : ℝ) • ‖w‖⁻¹ • w) |>.mpr
    have hn : z.val ≠ 0 := z.property
    apply ContDiffAt.contMDiffAt
    simp only [one_smul]
    exact (((contDiffAt_norm ℝ hn).inv (norm_ne_zero_iff.mpr hn)).smul contDiffAt_id)
  exact h.codRestrict_sphere (fun z ↦ (polar.symm z).1.property)

theorem radial : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (fun z : domain ↦ (chart ha hb).symm z |>.2) := by
  have he : (fun z : domain ↦ ((chart ha hb).symm z).2) = (fun z : domain ↦ Real.log ‖z.val‖ / Real.log a) := by
    ext z
    obtain ⟨v,t,h⟩ := exists_chart ha hb z
    rw [← h,chart_norm,Real.log_exp,mul_div_cancel_right₀ _ (Real.log_neg ha hb).ne,
      Homeomorph.symm_apply_apply]
  rw [he]
  intro z
  apply contMDiffAt_subtype_iff (f := fun w : E ↦ Real.log ‖w‖ / Real.log a) |>.mpr
  have hn : z.val ≠ 0 := z.property
  apply ContDiffAt.contMDiffAt
  exact ((contDiffAt_norm ℝ hn).log (norm_ne_zero_iff.mpr hn)).div_const _

theorem orbit_smooth : ContMDiff 𝓘(ℝ,E) 𝕊 ∞ (fun z : domain ↦ orbitMap ha hb z) := by
  have e : ContMDiff 𝓘(ℝ,ℝ) (𝓡 1) ∞ circleCover :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  exact direction.prodMk (e.comp (radial ha hb))

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
